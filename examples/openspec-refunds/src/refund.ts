const FULL_REFUND_DAYS = 30;
const LAST_REFUND_DAY = 60;

export type ReturnReason = 'changedMind' | 'wrongSize' | 'damaged';

export interface ReturnRequest {
  /** What the customer paid for the item, in cents. */
  paidCents: number;
  /** Whole days since delivery. The day of delivery is 0. */
  daysSinceDelivery: number;
  finalSale: boolean;
  reason: ReturnReason;
}

/** The refund for one returned item, in cents. */
export function refundCents(request: ReturnRequest): number {
  const { paidCents, daysSinceDelivery, finalSale, reason } = request;
  if (daysSinceDelivery > LAST_REFUND_DAY) return 0;
  if (reason === 'damaged') return paidCents;
  if (finalSale) return 0;
  if (daysSinceDelivery <= FULL_REFUND_DAYS) return paidCents;
  return Math.floor(paidCents / 2);
}
