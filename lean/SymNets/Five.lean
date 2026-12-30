import SymNets.Rules
import SymNets.Planar

/-! # Rules on five neurons (indices 0..4) : R2 (iii), R4, R5, R6, R7 -/
open Finset
namespace SymNets

variable {C : Fin 5 → Fin 5 → ℝ}

/-- every weight of a stable support with at least three elements is `< 1/2` -/
theorem Ess.half {ι : Type*} [Fintype ι] [DecidableEq ι] {C : ι → ι → ℝ} (hC : SymZero C)
    {S : Finset ι} {p : ι → ℝ} {l : ℝ} (h : Ess C S p l)
    {i j k : ι} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    p i < 1 / 2 := by
  -- `v = p - p i e_i`
  let u : ι → ℝ := fun x => if x = i then 1 else 0
  let v : ι → ℝ := fun x => 1 * p x + (-(p i)) * u x
  have hv0 : ∀ x, 0 ≤ v x := fun x => by
    by_cases e : x = i
    · subst e; simp [v, u]
    · simpa [v, u, e] using h.nonneg x
  have hvi : v i = 0 := by simp [v, u]
  have hvS : ∀ x, x ∉ S → v x = 0 := fun x hx => by
    have : x ≠ i := fun e => hx (e ▸ hi)
    simp [v, u, this, h.zero x hx]
  have hvj : 0 < v j := by simpa [v, u, hij.symm] using h.pos j hj
  have hvk : 0 < v k := by simpa [v, u, hik.symm] using h.pos k hk
  have hpp := h.B_right h.zero
  have hup := h.B_right (v := u) (fun x hx => by
    have : x ≠ i := fun e => hx (e ▸ hi)
    simp [u, this])
  have huu : B C u u = 0 := by unfold B; simp [u, hC.diag]
  have hB : B C v v = l * (1 - 2 * p i) := by
    simp only [v]
    rw [B_add_left, B_add_right hC, B_add_right hC, B_comm hC p u, hpp, hup, huu, h.sum]
    simp [u]; ring
  have hCnn : ∀ x y, x ∈ S → y ∈ S → 0 ≤ C x y := fun x y hx hy => by
    by_cases e : x = y
    · subst e; exact (hC.diag x).ge
    · exact (h.pair_pos hC hx hy e).le
  have hin : ∀ x, 0 ≤ v x * ∑ y, C x y * v y := fun x => by
    by_cases hx : x ∈ S
    · refine mul_nonneg (hv0 x) (Finset.sum_nonneg fun y _ => ?_)
      by_cases hy : y ∈ S
      · exact mul_nonneg (hCnn x y hx hy) (hv0 y)
      · rw [hvS y hy, mul_zero]
    · rw [hvS x hx, zero_mul]
  have hpos : 0 < B C v v := by
    refine Finset.sum_pos' (fun x _ => hin x) ⟨j, mem_univ j, mul_pos hvj ?_⟩
    refine Finset.sum_pos' (fun y _ => ?_) ⟨k, mem_univ k, mul_pos (h.pair_pos hC hj hk hjk) hvk⟩
    by_cases hy : y ∈ S
    · exact mul_nonneg (hCnn j y hj hy) (hv0 y)
    · rw [hvS y hy, mul_zero]
  have hl : 0 < l := by
    have : 0 < ∑ y, C i y * p y := by
      refine Finset.sum_pos' (fun y _ => ?_) ⟨j, mem_univ j, mul_pos (h.pair_pos hC hi hj hij) (h.pos j hj)⟩
      by_cases hy : y ∈ S
      · exact mul_nonneg (hCnn i y hi hy) (h.nonneg y)
      · rw [h.zero y hy, mul_zero]
    rwa [h.eq i hi] at this
  rw [hB] at hpos
  have := (mul_pos_iff_of_pos_left hl).1 hpos
  linarith

/-- R4 -/
theorem rule4 (hC : SymZero C) {p1 p2 p3 p4 : Fin 5 → ℝ} {l1 l2 l3 l4 : ℝ}
    (h1 : Ess C {0, 1} p1 l1) (h2 : Ess C {0, 2, 3} p2 l2) (h3 : Ess C {0, 2, 4} p3 l3)
    (h4 : Ess C {1, 3, 4} p4 l4) : False := by
  have c1 := h1.pair hC (by decide) (k := 3) (by decide) (by decide)
  have c03 := h2.pair_pos hC (i := 0) (j := 3) (by decide) (by decide) (by decide)
  have c04 := h3.pair_pos hC (i := 0) (j := 4) (by decide) (by decide) (by decide)
  -- neuron 0 outside {1,3,4}
  have a0 := h4.lt 0 (by decide)
  have a3 := h4.eq 3 (by decide)
  have sz := h4.sum
  have g4 := h4.half hC (i := 4) (j := 1) (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have z1 := h4.pos 1 (by decide); have z4 := h4.pos 4 (by decide)
  rw [Fin.sum_univ_five, h4.zero 0 (by decide), h4.zero 2 (by decide)] at a0 a3 sz
  rw [hC.diag] at a3
  have key1 : C 0 3 + C 0 4 < C 3 4 := by
    rw [hC.symm 3 1] at a3
    have e := mul_lt_mul_of_pos_left c1 z1
    have : p4 4 * (C 0 3 + C 0 4) < p4 4 * C 3 4 := by
      have : p4 1 = 1 - p4 3 - p4 4 := by linarith
      nlinarith
    exact lt_of_mul_lt_mul_left this z4.le
  -- neuron 4 outside {0,2,3}
  have b4 := h2.lt 4 (by decide)
  have b0 := h2.eq 0 (by decide)
  have sy := h2.sum
  have g2 := h2.half hC (i := 2) (j := 0) (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have y2 := h2.pos 2 (by decide); have y3 := h2.pos 3 (by decide)
  rw [Fin.sum_univ_five, h2.zero 1 (by decide), h2.zero 4 (by decide)] at b4 b0 sy
  rw [hC.diag] at b0
  rw [hC.symm 4 0, hC.symm 4 2, hC.symm 4 3] at b4
  have key2 : C 0 4 + C 2 4 < C 0 2 := by
    have e := mul_lt_mul_of_pos_left key1 y3
    have : p2 2 * (C 0 4 + C 2 4) < p2 2 * C 0 2 := by
      have : p2 0 = 1 - p2 2 - p2 3 := by linarith
      nlinarith
    exact lt_of_mul_lt_mul_left this y2.le
  -- triangle {0,2,4}
  have t0 := h3.eq 0 (by decide)
  have t2 := h3.eq 2 (by decide)
  have t4 := h3.eq 4 (by decide)
  have sx := h3.sum
  have g0 := h3.half hC (i := 0) (j := 2) (k := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g2' := h3.half hC (i := 2) (j := 0) (k := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have x0 := h3.pos 0 (by decide); have x2 := h3.pos 2 (by decide); have x4 := h3.pos 4 (by decide)
  have c02 := h3.pair_pos hC (i := 0) (j := 2) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_five, h3.zero 1 (by decide), h3.zero 3 (by decide)] at t0 t2 t4 sx
  rw [hC.diag] at t0 t2 t4
  rw [hC.symm 2 0] at t2
  rw [hC.symm 4 0, hC.symm 4 2] at t4
  obtain ⟨s, h, k, T⟩ := exists_tri (d := Real.sqrt (C 0 2) / 2) (c := C 0 2) (a := C 0 4) (b := C 2 4)
    (l := l3) (p1 := p3 0) (p2 := p3 2) (px := p3 4) (by positivity)
    (by rw [div_pow, Real.sq_sqrt c02.le]; ring) x0 x2 x4 g0 g2'
    (h3.half hC (i := 4) (j := 0) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by linarith) (by linarith) (by linarith) (by linarith)
  have e : C 0 2 = 4 * (Real.sqrt (C 0 2) / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt c02.le]; ring
  have := T.ha; have := T.hb; have := T.h2; have := mul_pos T.h0 T.k0
  nlinarith

end SymNets
