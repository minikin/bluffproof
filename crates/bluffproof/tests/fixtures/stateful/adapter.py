from lease import Lease


class Adapter:
    def __init__(self, setup):
        self.lease = Lease(setup["ttl"])

    def acquire(self, args):
        return {"granted": self.lease.acquire(args["client"], args["now"])}

    def release(self, args):
        return {"released": self.lease.release(args["client"])}

    def observe(self):
        return {"held": self.lease.holder is not None}
