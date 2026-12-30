import SymNets.Final
/-! n = 5: the 60 listed families are pairwise inequivalent, first half of the computation -/
namespace SymNets
/-- a permutation sends class `i` to itself or outside of the list -/
def Alone (i : ℕ) : Prop := (D5.perms.all fun f => D5.clsCodes.all fun c =>
  Nat.beq c (D5.clsCodes.getD i 0) || !(Nat.beq (codeOf f (D5.cls.getD i [])) c)) = true

theorem alone_0 : ∀ i < 10, Alone (0 + i) := by
  unfold Alone; decide +kernel
theorem alone_1 : ∀ i < 10, Alone (10 + i) := by
  unfold Alone; decide +kernel
theorem alone_2 : ∀ i < 10, Alone (20 + i) := by
  unfold Alone; decide +kernel
end SymNets
