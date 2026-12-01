//! Shared strict JSON wire validation helpers across all formal spec modules.

use std::fmt;

use serde::de::{DeserializeOwned, MapAccess, SeqAccess, Visitor, value::BorrowedStrDeserializer};
use serde::{Deserialize, Deserializer};
use serde_json::Value;

/// Maximum exact unsigned safe integer in IEEE-754 double (`2^53 - 1`).
pub const MAX_SAFE_INT: u64 = 9_007_199_254_740_991;

/// Error returned when decoding or range-validating a strict JSON wire payload.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WireError {
    /// Non-canonical numeric token, unterminated string, or unpaired UTF-16 surrogate escape.
    Token(String),
    /// JSON syntax error, duplicate object key, or schema/type mismatch (e.g. array-as-struct, object-as-enum).
    Json(String),
    /// Numeric field outside `0 ..= MAX_SAFE_INT`.
    Range(String),
}

impl fmt::Display for WireError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Token(msg) | Self::Json(msg) | Self::Range(msg) => f.write_str(msg),
        }
    }
}

impl std::error::Error for WireError {}

impl From<crate::RangeError> for WireError {
    fn from(err: crate::RangeError) -> Self {
        Self::Range(err.to_string())
    }
}

/// Deserializes a `u64` and rejects values greater than [`MAX_SAFE_INT`].
///
/// # Errors
///
/// Returns a Serde deserialization error if the value exceeds [`MAX_SAFE_INT`].
pub fn deserialize_safe_u64<'de, D>(deserializer: D) -> Result<u64, D::Error>
where
    D: Deserializer<'de>,
{
    let value = u64::deserialize(deserializer)?;
    if value > MAX_SAFE_INT {
        return Err(serde::de::Error::custom(format!(
            "integer value {value} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(value)
}

/// Deserializes a `Vec<u64>` and ensures every element satisfies `<= MAX_SAFE_INT`.
///
/// # Errors
///
/// Returns a Serde deserialization error if any element exceeds [`MAX_SAFE_INT`].
pub fn deserialize_safe_u64_vec<'de, D>(deserializer: D) -> Result<Vec<u64>, D::Error>
where
    D: Deserializer<'de>,
{
    let values = Vec::<u64>::deserialize(deserializer)?;
    for &value in &values {
        if value > MAX_SAFE_INT {
            return Err(serde::de::Error::custom(format!(
                "integer value {value} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
            )));
        }
    }
    Ok(values)
}

fn parse_hex4(bytes: &[u8]) -> Option<u16> {
    if bytes.len() < 4 {
        return None;
    }
    let mut acc: u16 = 0;
    for &b in &bytes[..4] {
        let nibble = match b {
            b'0'..=b'9' => u16::from(b - b'0'),
            b'a'..=b'f' => u16::from(b - b'a' + 10),
            b'A'..=b'F' => u16::from(b - b'A' + 10),
            _ => return None,
        };
        acc = (acc << 4) | nibble;
    }
    Some(acc)
}

fn validate_string_literal(bytes: &[u8], start: usize) -> Result<usize, WireError> {
    let mut i = start + 1;
    while i < bytes.len() {
        match bytes[i] {
            b'"' => return Ok(i + 1),
            b'\\' => {
                if i + 1 >= bytes.len() {
                    return Err(WireError::Token(String::from(
                        "trailing '\\' in JSON string",
                    )));
                }
                if bytes[i + 1] == b'u' {
                    let Some(cp) = bytes.get(i + 2..i + 6).and_then(parse_hex4) else {
                        return Err(WireError::Token(String::from(
                            "invalid or truncated \\uXXXX escape in JSON string",
                        )));
                    };
                    if (0xDC00..=0xDFFF).contains(&cp) {
                        return Err(WireError::Token(String::from(
                            "unpaired low UTF-16 surrogate escape in JSON string",
                        )));
                    }
                    if (0xD800..=0xDBFF).contains(&cp) {
                        if bytes.get(i + 6..i + 8) != Some(b"\\u") {
                            return Err(WireError::Token(String::from(
                                "unpaired high UTF-16 surrogate escape in JSON string",
                            )));
                        }
                        let Some(low) = bytes.get(i + 8..i + 12).and_then(parse_hex4) else {
                            return Err(WireError::Token(String::from(
                                "invalid trailing \\uXXXX surrogate escape in JSON string",
                            )));
                        };
                        if !(0xDC00..=0xDFFF).contains(&low) {
                            return Err(WireError::Token(String::from(
                                "unpaired high UTF-16 surrogate escape in JSON string",
                            )));
                        }
                        i += 12;
                    } else {
                        i += 6;
                    }
                } else {
                    i += 2;
                }
            }
            _ => i += 1,
        }
    }
    Err(WireError::Token(String::from(
        "unterminated JSON string literal",
    )))
}

/// Rejects fractional, exponent, `-0`, unpaired UTF-16 surrogates, and `-` when `!allow_signed`.
///
/// # Errors
///
/// Returns [`WireError::Token`] if any numeric token uses non-canonical syntax or any string
/// contains malformed or unpaired `\uXXXX` surrogate escapes.
pub fn validate_strict_integer_json_tokens(raw: &str, allow_signed: bool) -> Result<(), WireError> {
    let bytes = raw.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' => {
                i = validate_string_literal(bytes, i)?;
            }
            b'-' => {
                if !allow_signed {
                    return Err(WireError::Token(String::from(
                        "negative or '-0' integer token is not allowed",
                    )));
                }
                i += 1;
                if i >= bytes.len() {
                    return Err(WireError::Token(String::from(
                        "trailing '-' in number token",
                    )));
                }
                if bytes[i] == b'0' {
                    return Err(WireError::Token(String::from(
                        "'-0' or '-0...' integer token is not allowed",
                    )));
                }
                if !bytes[i].is_ascii_digit() {
                    return Err(WireError::Token(String::from(
                        "invalid '-' outside string literal",
                    )));
                }
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                if i < bytes.len() && matches!(bytes[i], b'.' | b'e' | b'E' | b'+' | b'-') {
                    return Err(WireError::Token(format!(
                        "non-canonical integer number token containing '{}'",
                        bytes[i] as char
                    )));
                }
            }
            b'0'..=b'9' => {
                i += 1;
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                if i < bytes.len() && matches!(bytes[i], b'.' | b'e' | b'E' | b'+' | b'-') {
                    return Err(WireError::Token(format!(
                        "non-canonical integer number token containing '{}'",
                        bytes[i] as char
                    )));
                }
            }
            _ => i += 1,
        }
    }
    Ok(())
}

/// Validates that raw JSON contains only strict unsigned integer number tokens and paired UTF-16 escapes.
///
/// # Errors
///
/// Returns [`WireError::Token`] on negative numbers, `-0`, floats, exponents, or unpaired surrogates.
pub fn validate_strict_unsigned_json_tokens(raw: &str) -> Result<(), WireError> {
    validate_strict_integer_json_tokens(raw, false)
}

struct NoDupValue(Value);

impl<'de> Deserialize<'de> for NoDupValue {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct NoDupVisitor;

        impl<'de> Visitor<'de> for NoDupVisitor {
            type Value = NoDupValue;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("any valid JSON value without duplicate object keys")
            }

            fn visit_bool<E>(self, v: bool) -> Result<Self::Value, E> {
                Ok(NoDupValue(Value::Bool(v)))
            }

            fn visit_i64<E>(self, v: i64) -> Result<Self::Value, E> {
                Ok(NoDupValue(Value::Number(v.into())))
            }

            fn visit_u64<E>(self, v: u64) -> Result<Self::Value, E> {
                Ok(NoDupValue(Value::Number(v.into())))
            }

            fn visit_f64<E>(self, v: f64) -> Result<Self::Value, E>
            where
                E: serde::de::Error,
            {
                serde_json::Number::from_f64(v)
                    .map(|n| NoDupValue(Value::Number(n)))
                    .ok_or_else(|| E::custom("non-finite JSON number"))
            }

            fn visit_str<E>(self, v: &str) -> Result<Self::Value, E> {
                Ok(NoDupValue(Value::String(v.to_owned())))
            }

            fn visit_string<E>(self, v: String) -> Result<Self::Value, E> {
                Ok(NoDupValue(Value::String(v)))
            }

            fn visit_unit<E>(self) -> Result<Self::Value, E> {
                Ok(NoDupValue(Value::Null))
            }

            fn visit_none<E>(self) -> Result<Self::Value, E> {
                Ok(NoDupValue(Value::Null))
            }

            fn visit_some<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
            where
                D: Deserializer<'de>,
            {
                NoDupValue::deserialize(deserializer)
            }

            fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
            where
                A: SeqAccess<'de>,
            {
                let mut items = Vec::with_capacity(seq.size_hint().unwrap_or(0));
                while let Some(NoDupValue(elem)) = seq.next_element()? {
                    items.push(elem);
                }
                Ok(NoDupValue(Value::Array(items)))
            }

            fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
            where
                A: MapAccess<'de>,
            {
                let mut obj = serde_json::Map::new();
                while let Some(key) = map.next_key::<String>()? {
                    if obj.contains_key(&key) {
                        return Err(serde::de::Error::custom(format!(
                            "duplicate object key '{key}'"
                        )));
                    }
                    let NoDupValue(val) = map.next_value()?;
                    obj.insert(key, val);
                }
                Ok(NoDupValue(Value::Object(obj)))
            }
        }

        deserializer.deserialize_any(NoDupVisitor)
    }
}

struct StrictValueDeserializer<'de>(&'de Value);

struct StrictSeqAccess<'de>(std::slice::Iter<'de, Value>);

impl<'de> SeqAccess<'de> for StrictSeqAccess<'de> {
    type Error = serde_json::Error;

    fn next_element_seed<T>(&mut self, seed: T) -> Result<Option<T::Value>, Self::Error>
    where
        T: serde::de::DeserializeSeed<'de>,
    {
        match self.0.next() {
            Some(val) => seed.deserialize(StrictValueDeserializer(val)).map(Some),
            None => Ok(None),
        }
    }
}

struct StrictMapAccess<'de>(serde_json::map::Iter<'de>, Option<&'de Value>);

impl<'de> MapAccess<'de> for StrictMapAccess<'de> {
    type Error = serde_json::Error;

    fn next_key_seed<K>(&mut self, seed: K) -> Result<Option<K::Value>, Self::Error>
    where
        K: serde::de::DeserializeSeed<'de>,
    {
        match self.0.next() {
            Some((k, v)) => {
                self.1 = Some(v);
                seed.deserialize(BorrowedStrDeserializer::<'de, serde_json::Error>::new(
                    k.as_str(),
                ))
                .map(Some)
            }
            None => Ok(None),
        }
    }

    fn next_value_seed<V>(&mut self, seed: V) -> Result<V::Value, Self::Error>
    where
        V: serde::de::DeserializeSeed<'de>,
    {
        let Some(val) = self.1.take() else {
            return Err(serde::de::Error::custom("map value requested without key"));
        };
        seed.deserialize(StrictValueDeserializer(val))
    }
}

impl<'de> Deserializer<'de> for StrictValueDeserializer<'de> {
    type Error = serde_json::Error;

    fn deserialize_any<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        match self.0 {
            Value::Null => visitor.visit_unit(),
            Value::Bool(b) => visitor.visit_bool(*b),
            Value::Number(n) => {
                if let Some(u) = n.as_u64() {
                    visitor.visit_u64(u)
                } else if let Some(i) = n.as_i64() {
                    visitor.visit_i64(i)
                } else {
                    Err(serde::de::Error::custom("unsupported non-integer number"))
                }
            }
            Value::String(s) => visitor.visit_borrowed_str(s.as_str()),
            Value::Array(items) => visitor.visit_seq(StrictSeqAccess(items.iter())),
            Value::Object(map) => visitor.visit_map(StrictMapAccess(map.iter(), None)),
        }
    }

    fn deserialize_bool<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        match self.0 {
            Value::Bool(b) => visitor.visit_bool(*b),
            _ => Err(serde::de::Error::custom("expected JSON boolean")),
        }
    }

    fn deserialize_i8<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        let v = i8::try_from(
            self.0
                .as_i64()
                .ok_or_else(|| serde::de::Error::custom("expected signed integer"))?,
        )
        .map_err(|_| serde::de::Error::custom("integer out of range for i8"))?;
        visitor.visit_i8(v)
    }

    fn deserialize_i16<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        let v = i16::try_from(
            self.0
                .as_i64()
                .ok_or_else(|| serde::de::Error::custom("expected signed integer"))?,
        )
        .map_err(|_| serde::de::Error::custom("integer out of range for i16"))?;
        visitor.visit_i16(v)
    }

    fn deserialize_i32<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        let v = i32::try_from(
            self.0
                .as_i64()
                .ok_or_else(|| serde::de::Error::custom("expected signed integer"))?,
        )
        .map_err(|_| serde::de::Error::custom("integer out of range for i32"))?;
        visitor.visit_i32(v)
    }

    fn deserialize_i64<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        let v = self
            .0
            .as_i64()
            .ok_or_else(|| serde::de::Error::custom("expected signed integer"))?;
        visitor.visit_i64(v)
    }

    fn deserialize_u8<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        let v = u8::try_from(
            self.0
                .as_u64()
                .ok_or_else(|| serde::de::Error::custom("expected unsigned integer"))?,
        )
        .map_err(|_| serde::de::Error::custom("integer out of range for u8"))?;
        visitor.visit_u8(v)
    }

    fn deserialize_u16<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        let v = u16::try_from(
            self.0
                .as_u64()
                .ok_or_else(|| serde::de::Error::custom("expected unsigned integer"))?,
        )
        .map_err(|_| serde::de::Error::custom("integer out of range for u16"))?;
        visitor.visit_u16(v)
    }

    fn deserialize_u32<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        let v = u32::try_from(
            self.0
                .as_u64()
                .ok_or_else(|| serde::de::Error::custom("expected unsigned integer"))?,
        )
        .map_err(|_| serde::de::Error::custom("integer out of range for u32"))?;
        visitor.visit_u32(v)
    }

    fn deserialize_u64<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        let v = self
            .0
            .as_u64()
            .ok_or_else(|| serde::de::Error::custom("expected unsigned integer"))?;
        visitor.visit_u64(v)
    }

    fn deserialize_str<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        match self.0 {
            Value::String(s) => visitor.visit_borrowed_str(s.as_str()),
            _ => Err(serde::de::Error::custom("expected JSON string")),
        }
    }

    fn deserialize_string<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        self.deserialize_str(visitor)
    }

    fn deserialize_option<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        match self.0 {
            Value::Null => visitor.visit_none(),
            _ => visitor.visit_some(self),
        }
    }

    fn deserialize_unit<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        match self.0 {
            Value::Null => visitor.visit_unit(),
            _ => Err(serde::de::Error::custom("expected JSON null")),
        }
    }

    fn deserialize_unit_struct<V>(
        self,
        _name: &'static str,
        visitor: V,
    ) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        self.deserialize_unit(visitor)
    }

    fn deserialize_newtype_struct<V>(
        self,
        _name: &'static str,
        visitor: V,
    ) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        visitor.visit_newtype_struct(self)
    }

    fn deserialize_seq<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        match self.0 {
            Value::Array(items) => visitor.visit_seq(StrictSeqAccess(items.iter())),
            _ => Err(serde::de::Error::custom("expected JSON array")),
        }
    }

    fn deserialize_tuple<V>(self, _len: usize, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        self.deserialize_seq(visitor)
    }

    fn deserialize_tuple_struct<V>(
        self,
        _name: &'static str,
        _len: usize,
        visitor: V,
    ) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        self.deserialize_seq(visitor)
    }

    fn deserialize_map<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        match self.0 {
            Value::Object(map) => visitor.visit_map(StrictMapAccess(map.iter(), None)),
            _ => Err(serde::de::Error::custom("expected JSON object")),
        }
    }

    fn deserialize_struct<V>(
        self,
        name: &'static str,
        _fields: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        // Reject Serde's default `visit_seq` fallback so arrays cannot masquerade as objects.
        match self.0 {
            Value::Object(map) => visitor.visit_map(StrictMapAccess(map.iter(), None)),
            _ => Err(serde::de::Error::custom(format!(
                "expected JSON object for struct '{name}'"
            ))),
        }
    }

    fn deserialize_enum<V>(
        self,
        name: &'static str,
        _variants: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        // Reject object-encoded unit enums such as `{"arr": null}` so Rust matches TS/Python/Lean.
        match self.0 {
            Value::String(s) => visitor.visit_enum(
                BorrowedStrDeserializer::<'de, serde_json::Error>::new(s.as_str()),
            ),
            _ => Err(serde::de::Error::custom(format!(
                "expected JSON string for enum '{name}'"
            ))),
        }
    }

    fn deserialize_identifier<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        self.deserialize_str(visitor)
    }

    fn deserialize_ignored_any<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        self.deserialize_any(visitor)
    }

    serde::forward_to_deserialize_any! {
        f32 f64 char bytes byte_buf i128 u128
    }
}

/// Strictly parses `raw` JSON into `T` with canonical integer, surrogate, key-uniqueness, object-struct, and string-enum enforcement.
///
/// # Errors
///
/// Returns [`WireError::Token`] for non-canonical numbers or unpaired UTF-16 surrogates, or
/// [`WireError::Json`] for syntax, duplicate-key, unknown-field, or shape violations.
pub fn from_json_strict<T: DeserializeOwned>(raw: &str) -> Result<T, WireError> {
    validate_strict_unsigned_json_tokens(raw)?;
    let mut de = serde_json::Deserializer::from_str(raw);
    let NoDupValue(value) =
        NoDupValue::deserialize(&mut de).map_err(|err| WireError::Json(err.to_string()))?;
    de.end().map_err(|err| WireError::Json(err.to_string()))?;
    T::deserialize(StrictValueDeserializer(&value)).map_err(|err| WireError::Json(err.to_string()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug, PartialEq, Eq, Deserialize)]
    #[serde(rename_all = "camelCase")]
    enum DummyKind {
        Arr,
        Str,
    }

    #[derive(Debug, PartialEq, Eq, Deserialize)]
    #[serde(rename_all = "camelCase", deny_unknown_fields)]
    struct DummyPayload {
        kind: DummyKind,
        opt: Option<DummyKind>,
        #[serde(deserialize_with = "deserialize_safe_u64")]
        count: u64,
        label: String,
    }

    #[test]
    fn rejects_object_tagged_enum_and_array_struct() {
        let obj_enum = r#"{"kind":{"arr":null},"opt":null,"count":1,"label":"ok"}"#;
        let err = from_json_strict::<DummyPayload>(obj_enum)
            .expect_err("object-tagged unit enum must fail");
        assert!(matches!(err, WireError::Json(_)));

        let arr_struct = r#"["arr",null,1,"ok"]"#;
        let err = from_json_strict::<DummyPayload>(arr_struct)
            .expect_err("positional array struct must fail");
        assert!(matches!(err, WireError::Json(_)));
    }

    #[test]
    fn rejects_duplicate_and_escaped_duplicate_keys() {
        let dup = r#"{"kind":"arr","kind":"str","opt":null,"count":1,"label":"ok"}"#;
        assert!(matches!(
            from_json_strict::<DummyPayload>(dup),
            Err(WireError::Json(_))
        ));

        let escaped_dup =
            r#"{"\u006b\u0069nd":"arr","kind":"str","opt":null,"count":1,"label":"ok"}"#;
        assert!(matches!(
            from_json_strict::<DummyPayload>(escaped_dup),
            Err(WireError::Json(_))
        ));
    }

    #[test]
    fn validates_utf16_surrogate_pairs_and_optional_enums() {
        let valid = r#"{"kind":"arr","opt":"str","count":1,"label":"hi \uD83D\uDE00"}"#;
        let parsed =
            from_json_strict::<DummyPayload>(valid).expect("paired surrogate must succeed");
        assert_eq!(parsed.opt, Some(DummyKind::Str));
        assert_eq!(parsed.label, "hi 😀");

        for bad in [
            r#"{"kind":"arr","opt":null,"count":1,"label":"\uD800"}"#,
            r#"{"kind":"arr","opt":null,"count":1,"label":"\uDC00"}"#,
            r#"{"kind":"arr","opt":null,"count":1,"label":"\uD800\u0041"}"#,
            r#"{"kind":"arr","opt":null,"count":1,"label":"\uD800\uD800"}"#,
        ] {
            let err =
                from_json_strict::<DummyPayload>(bad).expect_err("unpaired surrogate must fail");
            assert!(
                matches!(err, WireError::Token(_)),
                "expected Token error, got {err:?}"
            );
        }
    }
}
