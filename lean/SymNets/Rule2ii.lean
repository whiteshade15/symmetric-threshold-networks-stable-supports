import SymNets.Rules

open Finset
namespace SymNets
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : ι → ι → ℝ}

/-- R2 (ii): supports `P ∪ {a,b}`, `P ∪ {a} ∪ D`, `P ∪ {b} ∪ D` with `D` nonempty, `|P| ≤ 1`. -/
theorem rule2ii (hC : SymZero C) {P Q R : Finset ι} {p q r : ι → ℝ} {l m n : ℝ}
    (hp : Ess C P p l) (hq : Ess C Q q m) (hr : Ess C R r n) {a b c : ι}
    (haP : a ∈ P) (haQ : a ∈ Q) (haR : a ∉ R) (hbP : b ∈ P) (hbR : b ∈ R) (hbQ : b ∉ Q)
    (hcQ : c ∈ Q) (hcP : c ∉ P)
    (hQR : ∀ i, i ≠ a → i ≠ b → (i ∈ Q ↔ i ∈ R))
    (hPQ : ∀ i, i ≠ a → i ≠ b → i ∈ P → i ∈ Q)
    (hone : ∀ i j, i ∈ P → j ∈ P → i ≠ a → i ≠ b → j ≠ a → j ≠ b → i = j) : False := by
  have hca : c ≠ a := fun h => hcP (h ▸ haP)
  have hcb : c ≠ b := fun h => hcP (h ▸ hbP)
  have hcR : c ∈ R := (hQR c hca hcb).1 hcQ
  have h1 : min l m < n := lemmaL hC hp hq hr haP haQ
    (fun i hi h => by
      by_cases e : i = b
      · rwa [e]
      exact (hQR i h e).1 (hPQ i h e hi))
    (fun i hi h => by
      by_cases e : i = b
      · rwa [e]
      exact (hQR i h e).1 hi) hbP hbQ hcQ hcP
  have h2 : min l n < m := lemmaL hC hp hr hq hbP hbR
    (fun i hi h => by
      by_cases e : i = a
      · rwa [e]
      exact hPQ i e h hi)
    (fun i hi h => by
      by_cases e : i = a
      · rwa [e]
      exact (hQR i e h).2 hi) haP haR hcR hcP
  have hlm : l < m := by
    rcases min_lt_iff.1 h1 with a1 | a1 <;> rcases min_lt_iff.1 h2 with a2 | a2 <;> linarith
  have hln : l < n := by
    rcases min_lt_iff.1 h1 with a1 | a1 <;> rcases min_lt_iff.1 h2 with a2 | a2 <;> linarith
  have hpa := hp.pos a haP; have hqa := hq.pos a haQ
  have hpb := hp.pos b hbP; have hrb := hr.pos b hbR
  set α := p a / q a with hα
  set β := p b / r b with hβ
  have hα0 : 0 < α := div_pos hpa hqa
  have hβ0 : 0 < β := div_pos hpb hrb
  set T := α * m + β * n - l with hT
  let w : ι → ℝ := fun i => α * q i + β * r i - p i
  have hwa : w a = 0 := by simp only [w, hα, hr.zero a haR]; field_simp; ring
  have hwb : w b = 0 := by simp only [w, hβ, hq.zero b hbQ]; field_simp; ring
  have hwQ : ∀ i, i ∉ Q → w i = 0 := by
    intro i hi
    by_cases e : i = b
    · rw [e, hwb]
    have ha : i ≠ a := fun h => hi (h ▸ haQ)
    simp [w, hq.zero i hi, hr.zero i (fun h => hi ((hQR i ha e).2 h)),
      hp.zero i (fun h => hi (hPQ i ha e h))]
  have hwR : ∀ i, i ∉ R → w i = 0 := by
    intro i hi
    by_cases e : i = a
    · rw [e, hwa]
    have hb : i ≠ b := fun h => hi (h ▸ hbR)
    exact hwQ i (fun h => hi ((hQR i e hb).1 h))
  have hsum : ∑ i, w i = α + β - 1 := by
    simp only [w]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hp.sum, hq.sum, hr.sum]; ring
  have hCw : ∀ i, ∑ j, C i j * w j = α * ∑ j, C i j * q j + β * ∑ j, C i j * r j
      - ∑ j, C i j * p j := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [w]; ring
  -- `w > 0` on `Q \ P`
  have hwpos : ∀ i, i ∈ Q → i ∉ P → 0 < w i ∧ T < ∑ j, C i j * w j := by
    intro i hiQ hiP
    have ha : i ≠ a := fun h => hiP (h ▸ haP)
    have hb : i ≠ b := fun h => hiP (h ▸ hbP)
    have hiR := (hQR i ha hb).1 hiQ
    constructor
    · simp only [w, hp.zero i hiP]
      have := mul_pos hα0 (hq.pos i hiQ); have := mul_pos hβ0 (hr.pos i hiR); linarith
    · rw [hCw, hq.eq i hiQ, hr.eq i hiR]; have := hp.lt i hiP; linarith
  have hwT : ∀ i, i ∈ P → i ≠ a → i ≠ b → ∑ j, C i j * w j = T := by
    intro i hi ha hb
    have hiQ := hPQ i ha hb hi
    rw [hCw, hq.eq i hiQ, hr.eq i ((hQR i ha hb).1 hiQ), hp.eq i hi]
  have hterm : ∀ i, w i * T ≤ w i * ∑ j, C i j * w j := by
    intro i
    by_cases hiQ : i ∈ Q
    · by_cases hiP : i ∈ P
      · by_cases ha : i = a
        · rw [ha, hwa]; simp
        · have hb : i ≠ b := fun h => hbQ (h ▸ hiQ)
          rw [hwT i hiP ha hb]
      · obtain ⟨h3, h4⟩ := hwpos i hiQ hiP
        exact mul_le_mul_of_nonneg_left h4.le h3.le
    · rw [hwQ i hiQ]; simp
  have hB : (α + β - 1) * T < B C w w := by
    unfold B
    rw [← hsum, Finset.sum_mul]
    refine Finset.sum_lt_sum (fun i _ => hterm i) ⟨c, mem_univ c, ?_⟩
    obtain ⟨h3, h4⟩ := hwpos c hcQ hcP
    exact mul_lt_mul_of_pos_left h4 h3
  have k1 := hq.le hC hwQ
  have k2 := hr.le hC hwR
  rw [hsum] at k1 k2
  rcases lt_or_ge 0 (α + β - 1) with hs | hs
  · have e1 : T < m * (α + β - 1) := by
      by_contra h; push Not at h
      have := mul_le_mul_of_nonneg_left h hs.le; nlinarith
    have e2 : T < n * (α + β - 1) := by
      by_contra h; push Not at h
      have := mul_le_mul_of_nonneg_left h hs.le; nlinarith
    rcases le_total m n with h | h
    · nlinarith [mul_nonneg hβ0.le (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg hα0.le (sub_nonneg.2 h)]
  · by_cases hex : ∃ e, e ∈ P ∧ e ≠ a ∧ e ≠ b
    · obtain ⟨e, heP, hea, heb⟩ := hex
      have heQ := hPQ e hea heb heP
      have hw0 : ∀ j, j ≠ e → 0 ≤ w j := by
        intro j hj
        by_cases hjQ : j ∈ Q
        · by_cases hjP : j ∈ P
          · by_cases ha : j = a
            · rw [ha, hwa]
            · have hb : j ≠ b := fun h => hbQ (h ▸ hjQ)
              exact absurd (hone j e hjP heP ha hb hea heb) hj
          · exact (hwpos j hjQ hjP).1.le
        · rw [hwQ j hjQ]
      have hTpos : 0 < T := by
        rw [← hwT e heP hea heb]
        have hce : c ≠ e := fun h => hcP (h ▸ heP)
        refine Finset.sum_pos' (fun j _ => ?_) ⟨c, mem_univ c, ?_⟩
        · by_cases hj : j = e
          · rw [hj, hC.diag, zero_mul]
          · by_cases hjQ : j ∈ Q
            · exact mul_nonneg (hq.pair_pos hC heQ hjQ (Ne.symm hj)).le (hw0 j hj)
            · rw [hwQ j hjQ, mul_zero]
        · exact mul_pos (hq.pair_pos hC heQ hcQ hce.symm) (hwpos c hcQ hcP).1
      let u : ι → ℝ := fun i => if i = e then 1 else 0
      let z : ι → ℝ := fun i => 1 * w i + (-(α + β - 1)) * u i
      have hu : ∀ i, i ∉ Q → u i = 0 := fun i hi => by
        have : i ≠ e := fun h => hi (h ▸ heQ)
        simp [u, this]
      have hz := hq.le hC (v := z) (fun i hi => by simp [z, hwQ i hi, hu i hi])
      have hzs : ∑ i, z i = 0 := by
        simp only [z]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]; simp [u]
      have huw : B C u w = T := by
        unfold B; rw [← hwT e heP hea heb]; simp [u]
      have huu : B C u u = 0 := by unfold B; simp [u, hC.diag]
      rw [hzs] at hz
      simp only [z] at hz
      rw [B_add_left, B_add_right hC, B_add_right hC, B_comm hC w u, huw, huu] at hz
      nlinarith
    · push Not at hex
      have : 0 < ∑ i, w i := by
        refine Finset.sum_pos' (fun i _ => ?_) ⟨c, mem_univ c, (hwpos c hcQ hcP).1⟩
        by_cases hiQ : i ∈ Q
        · by_cases hiP : i ∈ P
          · by_cases ha : i = a
            · rw [ha, hwa]
            · rw [hex i hiP ha, hwb]
          · exact (hwpos i hiQ hiP).1.le
        · rw [hwQ i hiQ]
      rw [hsum] at this; linarith

end SymNets
