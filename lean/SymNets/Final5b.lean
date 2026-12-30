import SymNets.Final
/-! n = 5: each pattern used by the search is forbidden by one of the rules -/
namespace SymNets
theorem reasons5_ok : (∀ r ∈ D5.reasons, r.Ok) ∧ ∀ r ∈ D5.reasons5, r.Ok := by
  constructor <;> decide +kernel
theorem pats5_mem : ∀ l ∈ D5.pats, ∀ p ∈ l,
    p ∈ D5.reasons.map Pat.code ++ D5.reasons5.map Pat5.code := by decide +kernel
end SymNets
