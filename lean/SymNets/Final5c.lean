import SymNets.Final
/-! n = 5: each listed family is realised by an explicit rational network -/
namespace SymNets
/-- the certificate of class `k` is valid -/
def GoodAt (k : ℕ) : Prop :=
  Good 5 (net (D5.nets.getD k ((1, []), [])).1.1 (D5.nets.getD k ((1, []), [])).1.2)
    (D5.cls.getD k []) (D5.nets.getD k ((1, []), [])).2

theorem good_0 : ∀ i < 10, GoodAt (0 + i) := by
  unfold GoodAt; decide +kernel
theorem good_1 : ∀ i < 10, GoodAt (10 + i) := by
  unfold GoodAt; decide +kernel
theorem good_2 : ∀ i < 10, GoodAt (20 + i) := by
  unfold GoodAt; decide +kernel
theorem good_3 : ∀ i < 10, GoodAt (30 + i) := by
  unfold GoodAt; decide +kernel
theorem good_4 : ∀ i < 10, GoodAt (40 + i) := by
  unfold GoodAt; decide +kernel
theorem good_5 : ∀ i < 10, GoodAt (50 + i) := by
  unfold GoodAt; decide +kernel

theorem nets5_good (k : ℕ) (hk : k < D5.cls.length) : GoodAt k := by
  have hk : k < 60 := hk
  have h : k = 10 * (k / 10) + k % 10 := (Nat.div_add_mod k 10).symm
  have h1 : k % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have h2 : k / 10 < 6 := by omega
  rw [h]
  generalize k % 10 = r at h1
  generalize k / 10 = q at h2
  interval_cases q
  exacts [good_0 r h1, good_1 r h1, good_2 r h1, good_3 r h1, good_4 r h1, good_5 r h1]
end SymNets
