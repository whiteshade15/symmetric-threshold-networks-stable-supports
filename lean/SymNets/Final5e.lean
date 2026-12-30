import SymNets.Final
/-! n = 5: codes of the leaves -/
namespace SymNets
theorem dec0 : ((D5.leaves.drop 0).take 500).map (decode D5.perms D5.cls)
    = (D5.codes.drop 0).take 500 := eq_of_beq (by decide +kernel)
theorem dec1 : ((D5.leaves.drop 500).take 500).map (decode D5.perms D5.cls)
    = (D5.codes.drop 500).take 500 := eq_of_beq (by decide +kernel)
theorem dec2 : ((D5.leaves.drop 1000).take 500).map (decode D5.perms D5.cls)
    = (D5.codes.drop 1000).take 500 := eq_of_beq (by decide +kernel)
theorem dec3 : ((D5.leaves.drop 1500).take 500).map (decode D5.perms D5.cls)
    = (D5.codes.drop 1500).take 500 := eq_of_beq (by decide +kernel)

theorem split4 {α : Type*} (l : List α) (h : l.length ≤ 2000) :
    l = (l.drop 0).take 500 ++ ((l.drop 500).take 500 ++ ((l.drop 1000).take 500 ++
      (l.drop 1500).take 500)) := by
  have h3 : (l.drop 1500).take 500 = l.drop 1500 := List.take_of_length_le (by simp; omega)
  have h2 := List.take_append_drop 500 (l.drop 1000)
  have h1 := List.take_append_drop 500 (l.drop 500)
  have h0 := List.take_append_drop 500 l
  rw [List.drop_drop] at h1 h2
  rw [h3, List.drop_zero]
  norm_num at h1 h2
  rw [h2, h1, h0]

theorem leaves5 : D5.leaves.map (decode D5.perms D5.cls) = D5.codes := by
  rw [split4 D5.leaves (by decide +kernel), split4 D5.codes (by decide +kernel)]
  simp only [List.map_append, dec0, dec1, dec2, dec3]
end SymNets
