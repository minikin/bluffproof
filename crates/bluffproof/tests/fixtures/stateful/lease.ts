const bug = (name: string): boolean => process.env.BUGS === name;

type Holder = { client: string; since: number } | undefined;
let shared: Holder;

export class Lease {
  private readonly ttl: number;
  private holder: Holder;

  constructor(ttl: number) {
    this.ttl = ttl;
    this.holder = bug('shared') ? shared : undefined;
  }

  acquire(client: string, now: number): boolean {
    const { holder } = this;
    if (holder && holder.client !== client) {
      if (bug('panic')) throw new Error(`lost ${holder.client}`);
      if (bug('expiry') || BigInt(now) < BigInt(holder.since) + BigInt(this.ttl)) return false;
    }
    this.holder = shared = { client, since: now };
    return true;
  }

  release(client: string): boolean {
    if (this.holder?.client !== client) return false;
    this.holder = shared = undefined;
    return true;
  }

  held(): boolean {
    return this.holder !== undefined;
  }
}
