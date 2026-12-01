import Specs.LruCache

#print axioms Specs.LruCache.init_invariants
#print axioms Specs.LruCache.step_preserves_invariants
#print axioms Specs.LruCache.get_hit_moves_to_mru
#print axioms Specs.LruCache.get_miss_preserves_state
#print axioms Specs.LruCache.put_full_evicts_lru
#print axioms Specs.LruCache.put_existing_updates_without_eviction
#print axioms Specs.LruCache.evaluate_invariants_and_accounting
