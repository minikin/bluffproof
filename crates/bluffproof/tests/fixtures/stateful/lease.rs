use std::sync::Mutex;

fn bug(name: &str) -> bool {
    std::env::var("BUGS").is_ok_and(|bugs| bugs == name)
}

static SHARED: Mutex<Option<(String, u64)>> = Mutex::new(None);

pub struct Lease {
    ttl: u64,
    holder: Option<(String, u64)>,
}

impl Lease {
    pub fn new(ttl: u64) -> Self {
        let holder = if bug("shared") { SHARED.lock().unwrap().clone() } else { None };
        Self { ttl, holder }
    }

    pub fn acquire(&mut self, client: &str, now: u64) -> bool {
        if let Some((holder, since)) = &self.holder {
            assert!(!bug("panic") || holder == client, "lost {holder}");
            if holder != client && (bug("expiry") || now < since + self.ttl) {
                return false;
            }
        }
        self.holder = Some((client.into(), now));
        self.share();
        true
    }

    pub fn release(&mut self, client: &str) -> bool {
        let held = self.holder.as_ref().is_some_and(|holder| holder.0 == client);
        if held {
            self.holder = None;
            self.share();
        }
        held
    }

    pub fn held(&self) -> bool {
        self.holder.is_some()
    }

    fn share(&self) {
        SHARED.lock().unwrap().clone_from(&self.holder);
    }
}
