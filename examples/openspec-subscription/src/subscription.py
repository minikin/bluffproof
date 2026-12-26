class Subscription:
    """The life cycle of one paid subscription. Days are counted from its start, day 0."""

    def __init__(self, trial_days, grace_days):
        self.trial_days = trial_days
        self.grace_days = grace_days
        self.status = "trial"
        self.failed_on = None

    def payment_succeeded(self):
        if self.status == "cancelled":
            return
        self.status = "active"
        self.failed_on = None

    def payment_failed(self, day):
        # The payment provider retries, so more failures can follow the first one.
        if self.status != "active":
            return
        self.status = "pastDue"
        self.failed_on = day

    def cancel(self):
        self.status = "cancelled"

    def has_access(self, day):
        if self.status == "trial":
            return day < self.trial_days
        if self.status == "pastDue":
            return day <= self.failed_on + self.grace_days
        return self.status == "active"
