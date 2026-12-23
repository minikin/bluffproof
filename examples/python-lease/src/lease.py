class Lease:
    """Lets one client at a time work, for at most `ttl` seconds."""

    def __init__(self, ttl):
        self.ttl = ttl
        self.holder = None
        self.since = 0

    @property
    def held(self):
        return self.holder is not None

    def acquire(self, client, now):
        expired = now >= self.since + self.ttl
        if self.held and self.holder != client and not expired:
            return False
        self.holder, self.since = client, now
        return True

    def release(self, client):
        if self.holder != client:
            return False
        self.holder = None
        return True
