import SymNets.Basic

/-! # Exclusion rules R1, R2 (i)-(ii), R3 for any finite index type -/

open Finset
namespace SymNets
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : ι → ι → ℝ}

/-- fact (b) -/
theorem Ess.pair (hC : SymZero C) {i j : ι} (hij : i ≠ j) {p : ι → ℝ} {l : ℝ}
    (h : Ess C {i, j} p l) {k : ι} (hki : k ≠ i) (hkj : k ≠ j) : C i k + C j k < C i j := by
  have hz : ∀ m, m ∉ ({i, j} : Finset ι) → p m = 0 := h.zero
  have key : ∀ m, ∑ x, C m x * p x = C m i * p i + C m j * p j := fun m => by
    rw [← Finset.sum_subset (Finset.subset_univ {i, j}) (fun x _ hx => by rw [hz x hx, mul_zero]),
      Finset.sum_pair hij]
  have hs : p i + p j = 1 := by
    have := h.sum
    rwa [← Finset.sum_subset (Finset.subset_univ {i, j}) (fun x _ hx => hz x hx),
      Finset.sum_pair hij] at this
  have e1 := h.eq i (by simp)
  have e2 := h.eq j (by simp)
  have e3 := h.lt k (by simp [hki, hkj])
  rw [key] at e1 e2 e3
  rw [hC.diag] at e1 e2
  rw [hC.symm j i] at e2
  have hc : 0 < C i j := h.pair_pos hC (by simp) (by simp) hij
  have h1 : p i = p j := by
    have : C i j * (p i - p j) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hc.ne'
    · linarith
  have h2 : p i = 1 / 2 := by linarith
  have h3 : p j = 1 / 2 := by linarith
  rw [h2, h3] at e3; rw [h3] at e1
  rw [hC.symm i k, hC.symm j k]; linarith

theorem rule1 (hC : SymZero C) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {p q r : ι → ℝ} {l m n : ℝ} {T : Finset ι} (h1 : Ess C {i, k} p l) (h2 : Ess C {j, k} q m)
    (h3 : Ess C T r n) (hi : i ∈ T) (hj : j ∈ T) : False := by
  have a := h1.pair hC hik hij.symm hjk
  have b := h2.pair hC hjk hij hik
  have c := h3.pair_pos hC hi hj hij
  rw [hC.symm k j] at a; rw [hC.symm k i, hC.symm j i] at b
  linarith

/-- fact (c) -/
theorem Ess.single (hC : SymZero C) {i : ι} {p : ι → ℝ} {l : ℝ}
    (h : Ess C {i} p l) {k : ι} (hki : k ≠ i) : C k i < 0 := by
  have hz : ∀ m, m ∉ ({i} : Finset ι) → p m = 0 := h.zero
  have key : ∀ m, ∑ x, C m x * p x = C m i * p i := fun m => by
    rw [← Finset.sum_subset (Finset.subset_univ {i}) (fun x _ hx => by rw [hz x hx, mul_zero]),
      Finset.sum_singleton]
  have hs : p i = 1 := by
    have := h.sum
    rwa [← Finset.sum_subset (Finset.subset_univ {i}) (fun x _ hx => hz x hx),
      Finset.sum_singleton] at this
  have e1 := h.eq i (by simp)
  have e3 := h.lt k (by simp [hki])
  rw [key] at e1 e3
  rw [hC.diag, hs] at e1; rw [hs] at e3
  linarith

/-- R3: if every singleton except perhaps `{n}` is stable, so is `{n}`. -/
theorem rule3 {W : ι → ι → ℝ} (hW : SymZero W) (n : ι) (h : ∀ i, i ≠ n → Stable W {i}) :
    Stable W {n} := by
  have hneg : ∀ k, k ≠ n → W k n + 1 < 0 := by
    intro k hk
    obtain ⟨p, l, hp⟩ := (h k hk).ess hW
    have := hp.single (toC_symZero hW) (Ne.symm hk)
    rw [toC, if_neg (Ne.symm hk), hW.symm] at this
    exact this
  refine ⟨singleton_nonempty n, fun i => if i = n then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [mem_singleton] at hi; simp [hi]
  · intro i hi; rw [mem_singleton] at hi; simp [hi]
  · intro i hi; rw [mem_singleton] at hi; subst hi; simp [hW.diag]
  · intro k hk; rw [mem_singleton] at hk; simpa using hneg k hk
  · intro v hv hne
    have hz : ∀ i, i ≠ n → v i = 0 := fun i hi => hv i (by simpa using hi)
    have hvn : v n ≠ 0 := fun e => hne (funext fun i => by
      by_cases hi : i = n
      · rw [hi, e]; rfl
      · rw [hz i hi]; rfl)
    have : ∑ i, v i * (v i - ∑ j, W i j * v j) = v n * v n := by
      rw [Finset.sum_eq_single n (fun i _ hi => by rw [hz i hi, zero_mul]) (by simp),
        Finset.sum_eq_single n (fun i _ hi => by rw [hz i hi, mul_zero]) (by simp), hW.diag]
      ring
    rw [this]; exact mul_self_pos.2 hvn

/-- Lemma L. -/
theorem lemmaL (hC : SymZero C) {P Q R : Finset ι} {p q r : ι → ℝ} {l m n : ℝ}
    (hp : Ess C P p l) (hq : Ess C Q q m) (hr : Ess C R r n) {a : ι}
    (haP : a ∈ P) (haQ : a ∈ Q) (hPR : ∀ i ∈ P, i ≠ a → i ∈ R) (hQR : ∀ i ∈ Q, i ≠ a → i ∈ R)
    {b c : ι} (hb : b ∈ P) (hbQ : b ∉ Q) (hc : c ∈ Q) (hcP : c ∉ P) : min l m < n := by
  have hpa := hp.pos a haP
  have hqa := hq.pos a haQ
  set t := p a / q a with ht
  have htp : 0 < t := div_pos hpa hqa
  let v : ι → ℝ := fun i => 1 * p i + (-t) * q i
  have hv : ∀ i, i ∉ R → v i = 0 := by
    intro i hi
    by_cases hia : i = a
    · subst hia; simp only [v, ht]; field_simp; ring
    · have h1 : i ∉ P := fun h => hi (hPR i h hia)
      have h2 : i ∉ Q := fun h => hi (hQR i h hia)
      simp [v, hp.zero i h1, hq.zero i h2]
  have hle := hr.le hC hv
  have hsum : ∑ i, v i = 1 - t := by
    simp only [v]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.sum, hq.sum]
    ring
  have e : B C v v = l + t ^ 2 * m - 2 * t * B C q p := by
    have h1 := hp.B_right hp.zero; have h2 := hq.B_right hq.zero
    rw [hp.sum] at h1; rw [hq.sum] at h2
    simp only [v]
    rw [B_add_left, B_add_right hC, B_add_right hC, B_comm hC p q, h1, h2]; ring
  have l1 : B C q p < l := by
    have := hp.B_right_lt hq.nonneg hcP (hq.pos c hc); rwa [hq.sum, mul_one] at this
  have l2 : B C q p < m := by
    have := hq.B_right_lt hp.nonneg hbQ (hp.pos b hb); rwa [hp.sum, mul_one, B_comm hC] at this
  rw [hsum, e] at hle
  by_contra hcon
  push Not at hcon
  have h1 : n ≤ l := hcon.trans (min_le_left _ _)
  have h2 : n ≤ m := hcon.trans (min_le_right _ _)
  rcases le_total l m with h | h
  · nlinarith [mul_pos htp (sub_pos.2 l1), mul_nonneg (sq_nonneg t) (sub_nonneg.2 h),
      mul_nonneg (sq_nonneg (1 - t)) (sub_nonneg.2 h1)]
  · nlinarith [mul_pos htp (sub_pos.2 l2), mul_nonneg (sq_nonneg (1 - t)) (sub_nonneg.2 h2)]

/-- R2 (i): the three private blocks are single neurons. -/
theorem rule2i (hC : SymZero C) {P Q R : Finset ι} {p q r : ι → ℝ} {l m n : ℝ}
    (hp : Ess C P p l) (hq : Ess C Q q m) (hr : Ess C R r n) {a b c : ι}
    (haP : a ∈ P) (haQ : a ∈ Q) (haR : a ∉ R) (hbP : b ∈ P) (hbR : b ∈ R) (hbQ : b ∉ Q)
    (hcQ : c ∈ Q) (hcR : c ∈ R) (hcP : c ∉ P)
    (hP : ∀ i, i ≠ a → i ≠ b → i ≠ c → (i ∈ P ↔ i ∈ R)) 
    (hQ : ∀ i, i ≠ a → i ≠ b → i ≠ c → (i ∈ Q ↔ i ∈ R)) : False := by
  have h1 : min l m < n := lemmaL hC hp hq hr haP haQ
    (fun i hi h => by
      by_cases e : i = b
      · rwa [e]
      by_cases e' : i = c
      · rwa [e']
      exact (hP i h e e').1 hi)
    (fun i hi h => by
      by_cases e : i = b
      · rwa [e]
      by_cases e' : i = c
      · rwa [e']
      exact (hQ i h e e').1 hi) hbP hbQ hcQ hcP
  have h2 : min l n < m := lemmaL hC hp hr hq hbP hbR
    (fun i hi h => by
      by_cases e : i = a
      · rwa [e]
      by_cases e' : i = c
      · rwa [e']
      exact (hQ i e h e').2 ((hP i e h e').1 hi))
    (fun i hi h => by
      by_cases e : i = a
      · exact absurd (e ▸ hi) haR
      by_cases e' : i = c
      · rwa [e']
      exact (hQ i e h e').2 hi) haP haR hcR hcP
  have h3 : min m n < l := lemmaL hC hq hr hp hcQ hcR
    (fun i hi h => by
      by_cases e : i = a
      · rwa [e]
      by_cases e' : i = b
      · rwa [e']
      exact (hP i e e' h).2 ((hQ i e e' h).1 hi))
    (fun i hi h => by
      by_cases e : i = a
      · exact absurd (e ▸ hi) haR
      by_cases e' : i = b
      · rwa [e']
      exact (hP i e e' h).2 hi) haQ haR hbR hbQ
  rcases min_lt_iff.1 h1 with a1 | a1 <;> rcases min_lt_iff.1 h2 with a2 | a2 <;>
    rcases min_lt_iff.1 h3 with a3 | a3 <;> linarith

end SymNets
