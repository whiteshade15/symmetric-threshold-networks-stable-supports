import Mathlib

/-! # Stable supports of symmetric threshold-linear networks: definitions and basic facts -/

open Finset
namespace SymNets
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `σ` is the support of a (strictly) stable fixed point of `x' = -x + [W x + 1]₊`:
there is `x`, positive on `σ` and zero elsewhere, with `x = W x + 1` on `σ`, strictly negative input
outside `σ`, and `I - W` positive definite on the coordinates of `σ`. -/
def Stable (W : ι → ι → ℝ) (σ : Finset ι) : Prop :=
  σ.Nonempty ∧ ∃ x : ι → ℝ,
    (∀ i ∈ σ, 0 < x i) ∧ (∀ i, i ∉ σ → x i = 0) ∧
    (∀ i ∈ σ, x i = ∑ j, W i j * x j + 1) ∧
    (∀ k, k ∉ σ → ∑ j, W k j * x j + 1 < 0) ∧
    (∀ v : ι → ℝ, (∀ i, i ∉ σ → v i = 0) → v ≠ 0 → 0 < ∑ i, v i * (v i - ∑ j, W i j * v j))

/-- Symmetric with zero diagonal. -/
structure SymZero (C : ι → ι → ℝ) : Prop where
  symm : ∀ i j, C i j = C j i
  diag : ∀ i, C i i = 0

/-- bilinear form -/
def B (C : ι → ι → ℝ) (u v : ι → ℝ) : ℝ := ∑ i, u i * ∑ j, C i j * v j

/-- Reformulation on the simplex, for `C i j = W i j + 1` (`i ≠ j`), `C i i = 0`. -/
structure Ess (C : ι → ι → ℝ) (S : Finset ι) (p : ι → ℝ) (l : ℝ) : Prop where
  pos : ∀ i ∈ S, 0 < p i
  zero : ∀ i, i ∉ S → p i = 0
  sum : ∑ i, p i = 1
  eq : ∀ i ∈ S, ∑ j, C i j * p j = l
  lt : ∀ k, k ∉ S → ∑ j, C k j * p j < l
  neg : ∀ v : ι → ℝ, (∀ i, i ∉ S → v i = 0) → ∑ i, v i = 0 → v ≠ 0 → B C v v < 0

def toC (W : ι → ι → ℝ) (i j : ι) : ℝ := if i = j then 0 else W i j + 1

omit [Fintype ι] in
theorem toC_symZero {W : ι → ι → ℝ} (h : SymZero W) : SymZero (toC W) :=
  ⟨fun i j => by unfold toC; by_cases e : i = j
                 · subst e; rfl
                 · rw [if_neg e, if_neg (Ne.symm e), h.symm i j], fun i => by simp [toC]⟩

theorem toC_sum {W : ι → ι → ℝ} (h : SymZero W) (i : ι) (v : ι → ℝ) :
    ∑ j, toC W i j * v j = ∑ j, W i j * v j + ∑ j, v j - v i := by
  have : ∀ j, toC W i j * v j = W i j * v j + v j - (if i = j then v j else 0) := by
    intro j; unfold toC; by_cases e : i = j
    · subst e; simp [h.diag]
    · simp [e]; ring
  simp_rw [this]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]; simp

theorem Stable.ess {W : ι → ι → ℝ} (h : SymZero W) {σ : Finset ι} (hs : Stable W σ) :
    ∃ p l, Ess (toC W) σ p l := by
  obtain ⟨⟨i0, hi0⟩, x, hpos, hzero, heq, hlt, hpd⟩ := hs
  set s := ∑ i, x i with hs
  have hsp : 0 < s := by
    have hnn : ∀ i ∈ (univ : Finset ι), 0 ≤ x i := fun i _ => by
      by_cases hi : i ∈ σ
      · exact (hpos i hi).le
      · exact (hzero i hi).ge
    exact lt_of_lt_of_le (hpos i0 hi0) (Finset.single_le_sum hnn (mem_univ i0))
  have hC : ∀ i, ∑ j, toC W i j * (x j / s) = (∑ j, W i j * x j + s - x i) / s := by
    intro i
    rw [← toC_sum h i x, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨fun i => x i / s, 1 - 1 / s, ⟨fun i hi => div_pos (hpos i hi) hsp,
    fun i hi => by simp [hzero i hi], ?_, ?_, ?_, ?_⟩⟩
  · rw [← Finset.sum_div]; exact div_self hsp.ne'
  · intro i hi
    rw [hC i]; have := heq i hi
    field_simp; linarith
  · intro k hk
    rw [hC k, hzero k hk]; have := hlt k hk
    rw [div_lt_iff₀ hsp]; field_simp; linarith
  · intro v hv hsum hne
    have := hpd v hv hne
    unfold B
    have e : ∑ i, v i * ∑ j, toC W i j * v j = - ∑ i, v i * (v i - ∑ j, W i j * v j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [toC_sum h i v, hsum]; ring
    rw [e]; linarith

section forms
variable {C : ι → ι → ℝ}

omit [DecidableEq ι] in
theorem B_comm (h : SymZero C) (u v : ι → ℝ) : B C u v = B C v u := by
  unfold B
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h.symm]; ring

omit [DecidableEq ι] in
theorem B_add_left (u v w : ι → ℝ) (a b : ℝ) :
    B C (fun i => a * u i + b * v i) w = a * B C u w + b * B C v w := by
  unfold B; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq ι] in
theorem B_add_right (h : SymZero C) (u v w : ι → ℝ) (a b : ℝ) :
    B C w (fun i => a * u i + b * v i) = a * B C w u + b * B C w v := by
  rw [B_comm h, B_add_left, B_comm h u, B_comm h v]

omit [DecidableEq ι] in
/-- if `v` is supported in `S` then `B v p = l * ∑ v`. -/
theorem Ess.B_right {S : Finset ι} {p : ι → ℝ} {l : ℝ} (h : Ess C S p l) {v : ι → ℝ}
    (hv : ∀ i, i ∉ S → v i = 0) : B C v p = l * ∑ i, v i := by
  unfold B; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [h.eq i hi]; ring
  · rw [hv i hi]; ring

omit [DecidableEq ι] in
theorem Ess.B_right_lt {S : Finset ι} {p : ι → ℝ} {l : ℝ} (h : Ess C S p l) {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) {k : ι} (hk : k ∉ S) (hkv : 0 < v k) : B C v p < l * ∑ i, v i := by
  unfold B; rw [Finset.mul_sum]
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨k, mem_univ k, ?_⟩
  · by_cases hi : i ∈ S
    · rw [h.eq i hi]; linarith [mul_comm l (v i)]
    · nlinarith [h.lt i hi, hv i]
  · nlinarith [h.lt k hk]

omit [DecidableEq ι] in
theorem Ess.nonneg {S : Finset ι} {p : ι → ℝ} {l : ℝ} (h : Ess C S p l) (i : ι) : 0 ≤ p i := by
  by_cases hi : i ∈ S
  · exact (h.pos i hi).le
  · exact (h.zero i hi).ge

omit [DecidableEq ι] in
/-- inequality (1) -/
theorem Ess.le (hC : SymZero C) {S : Finset ι} {p : ι → ℝ} {l : ℝ} (h : Ess C S p l) {v : ι → ℝ}
    (hv : ∀ i, i ∉ S → v i = 0) : B C v v ≤ l * (∑ i, v i) ^ 2 := by
  set s := ∑ i, v i with hs
  let u : ι → ℝ := fun i => 1 * v i + (-s) * p i
  have hu0 : ∀ i, i ∉ S → u i = 0 := fun i hi => by simp [u, hv i hi, h.zero i hi]
  have hus : ∑ i, u i = 0 := by
    simp only [u]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h.sum]; simp [hs]
  have huu : B C u u ≤ 0 := by
    by_cases hne : u = 0
    · rw [hne]; simp [B]
    · exact (h.neg u hu0 hus hne).le
  have e : B C u u = B C v v - l * s ^ 2 := by
    have h1 := h.B_right hv
    have h2 := h.B_right h.zero
    rw [h.sum] at h2
    simp only [u]
    rw [B_add_left, B_add_right hC, B_add_right hC, B_comm hC p v, h1, h2]; ring
  linarith

theorem Ess.pair_pos (hC : SymZero C) {S : Finset ι} {p : ι → ℝ} {l : ℝ} (h : Ess C S p l)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) : 0 < C i j := by
  have := h.neg (fun k => (if k = i then 1 else 0) + (if k = j then -1 else 0))
    (fun k hk => by
      have h1 : k ≠ i := fun e => hk (e ▸ hi)
      have h2 : k ≠ j := fun e => hk (e ▸ hj)
      simp [h1, h2])
    (by rw [Finset.sum_add_distrib]; simp)
    (fun e => by have := congrFun e i; simp [hij] at this)
  unfold B at this
  simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq', mem_univ, if_true, one_mul, mul_neg, neg_mul, hC.diag, hC.symm j i,
    neg_add, Finset.sum_neg_distrib, neg_neg] at this
  linarith

end forms
end SymNets
