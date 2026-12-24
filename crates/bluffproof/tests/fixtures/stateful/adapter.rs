struct Adapter(planted::Lease);

impl Adapter {
    fn start(setup: &Json) -> Self {
        Self(planted::Lease::new(setup.nat("ttl")))
    }

    fn acquire(&mut self, args: &Json) -> Json {
        let granted = self.0.acquire(args.text("client"), args.nat("now"));
        Json::object([("granted", Json::Bool(granted))])
    }

    fn release(&mut self, args: &Json) -> Json {
        let released = self.0.release(args.text("client"));
        Json::object([("released", Json::Bool(released))])
    }

    fn observe(&self) -> Json {
        Json::object([("held", Json::Bool(self.0.held()))])
    }
}
