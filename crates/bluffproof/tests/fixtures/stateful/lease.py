import os


def bug(name):
    return os.environ.get("BUGS") == name


shared = None
granted = 0


class Lease:
    def __init__(self, ttl):
        self.ttl = ttl
        self.holder = shared if bug("shared") else None

    def acquire(self, client, now):
        if self.holder and self.holder[0] != client:
            if bug("panic"):
                raise ValueError("lost " + self.holder[0])
            if bug("expiry") or now < self.holder[1] + self.ttl:
                return False
        global granted
        granted += 1
        if bug("chance") and granted == 1000:
            return False
        self.share((client, now))
        return True

    def release(self, client):
        if not self.holder or self.holder[0] != client:
            return False
        self.share(None)
        return True

    def share(self, holder):
        global shared
        self.holder = shared = holder
