mod catch_all;
pub(crate) mod compiler;
mod go;
pub(crate) mod harness;
mod infer;
pub(crate) mod inputs;
pub(crate) mod machine;
mod markdown;
mod markdown_blocks;
pub(crate) mod openspec;
mod outcome;
mod parse;
mod placeholder;
pub(crate) mod ranges;
mod rename;
pub(crate) mod sampler;
mod scenarios;
mod types;
mod values;

#[cfg(test)]
mod misreadings;

#[cfg(test)]
mod tests;

pub(crate) use infer::parse_unique_json;
pub(crate) use markdown_blocks::{is_invisible, section_heading};
#[cfg(test)]
pub(crate) use parse::parse_feature;
pub(crate) use parse::{
    dialect_and_stem, draft_slug, feature_stem, module_name, parse_feature_with_dialect, slugify,
};
pub(crate) use types::{Dialect, FeatureSpec, Scenario};

pub(in crate::gherkin) use infer::{SeenTags, infer_object, is_safe_int, known_fields, merge};
pub(in crate::gherkin) use markdown::is_struck;
pub(in crate::gherkin) use markdown_blocks::{
    atx_heading, is_gfm_delimiter_row, is_named_tag_prefix, is_thematic_break, is_unicode_blank,
    parse_markdown_tags, strip_list_marker, without_invisible,
};
pub(in crate::gherkin) use parse::{field_name, finish_block, finish_feature, parse_row};
pub(in crate::gherkin) use scenarios::{
    check_field_words, is_table_header, read_bindings, substitute,
};
#[cfg(test)]
pub(in crate::gherkin) use types::SourceLines;
pub(in crate::gherkin) use types::{
    Attachment, Bindings, Block, Case, Clause, Columns, FILE_LINES, Feature, Fields, KnownWireType,
    Line, MAX_SAFE_INT, STRUCK_HEADING, Site, Step, StepLines, WireType, error, key_valid, title,
};
