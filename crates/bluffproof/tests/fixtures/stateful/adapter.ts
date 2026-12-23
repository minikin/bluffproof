import { Lease } from '../src/lease.ts';

class Adapter {
  private readonly lease: Lease;

  constructor(setup: Setup) {
    this.lease = new Lease(setup.ttl);
  }

  async acquire(args: AcquireArgs): Promise<AcquireResult> {
    return { granted: this.lease.acquire(args.client, args.now) };
  }

  release(args: ReleaseArgs): ReleaseResult {
    return { released: this.lease.release(args.client) };
  }

  observe(): Observed {
    return { held: this.lease.held() };
  }
}
