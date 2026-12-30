import SymNets.Final5f
/-! second half -/
namespace SymNets
theorem alone_3 : ∀ i < 10, Alone (30 + i) := by
  unfold Alone; decide +kernel
theorem alone_4 : ∀ i < 10, Alone (40 + i) := by
  unfold Alone; decide +kernel
theorem alone_5 : ∀ i < 10, Alone (50 + i) := by
  unfold Alone; decide +kernel
end SymNets
