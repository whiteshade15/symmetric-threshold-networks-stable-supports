import SymNets.Five

/-! # R2 (iii), R5, R6, R7 on five neurons -/
open Finset
namespace SymNets

/-- coordinates and lemma M for a stable triple `{i,j,x}` with base `{i,j}` -/
theorem Ess.tri {ι : Type*} [Fintype ι] [DecidableEq ι] {C : ι → ι → ℝ} (hC : SymZero C)
    {i j x : ι} (hij : i ≠ j) (hix : i ≠ x) (hjx : j ≠ x) {p : ι → ℝ} {l : ℝ}
    (h : Ess C {i, j, x} p l) {d : ℝ} (hd : 0 < d) (hc : C i j = 4 * d ^ 2) :
    ∃ s h k, Tri d (C i x) (C j x) s h k (p x) ∧
      ∀ y, y ≠ i → y ≠ j → y ≠ x → ∀ s' h' k' px', Tri d (C i y) (C j y) s' h' k' px' →
        k * C x y < k * ((s - s') ^ 2 + h ^ 2 + h' ^ 2) - 2 * h * h' * k' := by
  have key : ∀ f : ι → ℝ, (∀ m, m ∉ ({i, j, x} : Finset ι) → f m = 0) → ∑ m, f m = f i + f j + f x := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ {i, j, x}) (fun m _ hm => hf m hm),
      Finset.sum_insert (by simp [hij, hix]), Finset.sum_pair hjx, add_assoc]
  have kC : ∀ m, ∑ n, C m n * p n = C m i * p i + C m j * p j + C m x * p x := fun m =>
    key _ fun n hn => by rw [h.zero n hn, mul_zero]
  have mi : i ∈ ({i, j, x} : Finset ι) := by simp
  have mj : j ∈ ({i, j, x} : Finset ι) := by simp
  have mx : x ∈ ({i, j, x} : Finset ι) := by simp
  have hs := h.sum; rw [key p h.zero] at hs
  have e1 := h.eq i mi; have e2 := h.eq j mj; have e3 := h.eq x mx
  rw [kC, hC.diag] at e1 e2 e3
  rw [hC.symm j i] at e2; rw [hC.symm x i, hC.symm x j] at e3
  have E1 : p j * C i j + p x * C i x = l := by linarith
  have E2 : p i * C i j + p x * C j x = l := by linarith
  have E3 : p i * C i x + p j * C j x = l := by linarith
  obtain ⟨s, hh, k, T⟩ := exists_tri hd hc (h.pos i mi) (h.pos j mj) (h.pos x mx)
    (h.half hC mi mj mx hij hix hjx) (h.half hC mj mi mx hij.symm hjx hix)
    (h.half hC mx mi mj hix.symm hjx.symm hij) hs E1 E2 E3
  refine ⟨s, hh, k, T, fun y hyi hyj hyx s' h' k' px' T' => ?_⟩
  refine T.bound hc hd hs E1 E2 E3 T' ?_
  have := h.lt y (by simp [hyi, hyj, hyx])
  rw [kC, hC.symm y i, hC.symm y j, hC.symm y x] at this
  linarith

variable {C : Fin 5 → Fin 5 → ℝ}

theorem exists_base {c : ℝ} (hc : 0 < c) : ∃ d : ℝ, 0 < d ∧ c = 4 * d ^ 2 :=
  ⟨Real.sqrt c / 2, by positivity, by rw [div_pow, Real.sq_sqrt hc.le]; ring⟩

/-- common part of R5 and R6 -/
theorem rule56 (hC : SymZero C) {p1 p2 p3 r : Fin 5 → ℝ} {l1 l2 l3 L : ℝ} {R : Finset (Fin 5)}
    (h1 : Ess C {0, 1, 2} p1 l1) (h2 : Ess C {0, 1, 3} p2 l2) (h3 : Ess C {0, 1, 4} p3 l3)
    (h4 : Ess C R r L) (m1 : 1 ∉ R) (m2 : 2 ∈ R) (m3 : 3 ∈ R) (m4 : 4 ∈ R) : False := by
  obtain ⟨d, hd, hc⟩ := exists_base (h1.pair_pos hC (i := 0) (j := 1) (by decide) (by decide) (by decide))
  obtain ⟨s2, u2, k2, T2, M2⟩ := h1.tri hC (by decide) (by decide) (by decide) hd hc
  obtain ⟨s3, u3, k3, T3, M3⟩ := h2.tri hC (by decide) (by decide) (by decide) hd hc
  obtain ⟨s4, u4, k4, T4, M4⟩ := h3.tri hC (by decide) (by decide) (by decide) hd hc
  have r2 := h4.pos 2 m2; have r3 := h4.pos 3 m3; have r4 := h4.pos 4 m4
  have r0 := h4.nonneg 0
  have hs := h4.sum
  have e2 := h4.eq 2 m2; have e3 := h4.eq 3 m3; have e4 := h4.eq 4 m4
  have e1 := h4.lt 1 m1
  have e0 : ∑ j, C 0 j * r j ≤ L := by
    by_cases h : (0 : Fin 5) ∈ R
    · exact (h4.eq 0 h).le
    · exact (h4.lt 0 h).le
  have ec : r 0 = 0 ∨ ∑ j, C 0 j * r j = L := by
    by_cases h : (0 : Fin 5) ∈ R
    · exact Or.inr (h4.eq 0 h)
    · exact Or.inl (h4.zero 0 h)
  rw [Fin.sum_univ_five, h4.zero 1 m1] at hs
  rw [Fin.sum_univ_five, h4.zero 1 m1, hC.diag] at e0 e1 e2 e3 e4 ec
  rw [hC.symm 1 0, hc] at e1
  rw [hC.symm 2 0] at e2
  rw [hC.symm 3 0, hC.symm 3 2] at e3
  rw [hC.symm 4 0, hC.symm 4 2, hC.symm 4 3] at e4
  have ec' : r 0 = 0 ∨ r 2 * C 0 2 + r 3 * C 0 3 + r 4 * C 0 4 = L := by
    rcases ec with h | h
    · exact Or.inl h
    · right; linarith
  have b23 := M2 3 (by decide) (by decide) (by decide) _ _ _ _ T3
  have b24 := M2 4 (by decide) (by decide) (by decide) _ _ _ _ T4
  have b32 := M3 2 (by decide) (by decide) (by decide) _ _ _ _ T2
  have b34 := M3 4 (by decide) (by decide) (by decide) _ _ _ _ T4
  have b42 := M4 2 (by decide) (by decide) (by decide) _ _ _ _ T2
  have b43 := M4 3 (by decide) (by decide) (by decide) _ _ _ _ T3
  rw [hC.symm 3 2] at b32
  rw [hC.symm 4 2] at b42
  rw [hC.symm 4 3] at b43
  by_cases h23 : k2 ≤ k3
  · by_cases h24 : k2 ≤ k4
    · exact core56 (L := L) hd T2 T3 T4 h23 h24 r0 r2 r3 r4 (by linarith) b23 b24 (by linarith)
        (by linarith) (by linarith) (ec'.imp_right fun h => by linarith)
    · push Not at h24
      exact core56 (L := L) hd T4 T2 T3 h24.le (h24.le.trans h23) r0 r4 r2 r3 (by linarith) b42 b43
        (by linarith) (by linarith) (by linarith) (ec'.imp_right fun h => by linarith)
  · push Not at h23
    by_cases h34 : k3 ≤ k4
    · exact core56 (L := L) hd T3 T2 T4 h23.le h34 r0 r3 r2 r4 (by linarith) b32 b34 (by linarith)
        (by linarith) (by linarith) (ec'.imp_right fun h => by linarith)
    · push Not at h34
      exact core56 (L := L) hd T4 T2 T3 (h34.le.trans h23.le) h34.le r0 r4 r2 r3 (by linarith) b42 b43
        (by linarith) (by linarith) (by linarith) (ec'.imp_right fun h => by linarith)

theorem rule5 (hC : SymZero C) {p1 p2 p3 r : Fin 5 → ℝ} {l1 l2 l3 L : ℝ}
    (h1 : Ess C {0, 1, 2} p1 l1) (h2 : Ess C {0, 1, 3} p2 l2) (h3 : Ess C {0, 1, 4} p3 l3)
    (h4 : Ess C {2, 3, 4} r L) : False :=
  rule56 hC h1 h2 h3 h4 (by decide) (by decide) (by decide) (by decide)

theorem rule6 (hC : SymZero C) {p1 p2 p3 r : Fin 5 → ℝ} {l1 l2 l3 L : ℝ}
    (h1 : Ess C {0, 1, 2} p1 l1) (h2 : Ess C {0, 1, 3} p2 l2) (h3 : Ess C {0, 1, 4} p3 l3)
    (h4 : Ess C {0, 2, 3, 4} r L) : False :=
  rule56 hC h1 h2 h3 h4 (by decide) (by decide) (by decide) (by decide)

/-- R7 -/
theorem rule7 (hC : SymZero C) {p1 p2 p3 r : Fin 5 → ℝ} {l1 l2 l3 L : ℝ}
    (h1 : Ess C {0, 1} p1 l1) (h2 : Ess C {0, 2, 3} p2 l2) (h3 : Ess C {0, 2, 4} p3 l3)
    (h4 : Ess C {1, 2, 3, 4} r L) : False := by
  obtain ⟨d, hd, hc⟩ := exists_base (h2.pair_pos hC (i := 0) (j := 2) (by decide) (by decide) (by decide))
  obtain ⟨s3, u3, k3, T3, M3⟩ := h2.tri hC (by decide) (by decide) (by decide) hd hc
  obtain ⟨s4, u4, k4, T4, M4⟩ := h3.tri hC (by decide) (by decide) (by decide) hd hc
  have c2 := h1.pair hC (by decide) (k := 2) (by decide) (by decide)
  have c3 := h1.pair hC (by decide) (k := 3) (by decide) (by decide)
  have c4 := h1.pair hC (by decide) (k := 4) (by decide) (by decide)
  have r1 := h4.pos 1 (by decide); have r3 := h4.pos 3 (by decide); have r4 := h4.pos 4 (by decide)
  have g3 := h4.half hC (i := 3) (j := 1) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g4 := h4.half hC (i := 4) (j := 1) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs := h4.sum
  have e0 := h4.lt 0 (by decide)
  have e2 := h4.eq 2 (by decide); have e3 := h4.eq 3 (by decide); have e4 := h4.eq 4 (by decide)
  rw [Fin.sum_univ_five, h4.zero 0 (by decide)] at hs
  rw [Fin.sum_univ_five, h4.zero 0 (by decide), hC.diag] at e0 e2 e3 e4
  rw [hC.symm 2 1] at e2
  rw [hC.symm 3 1, hC.symm 3 2] at e3
  rw [hC.symm 4 1, hC.symm 4 2, hC.symm 4 3] at e4
  have m2 := mul_lt_mul_of_pos_left c2 r1
  have m3 := mul_lt_mul_of_pos_left c3 r1
  have m4 := mul_lt_mul_of_pos_left c4 r1
  have b34 := M3 4 (by decide) (by decide) (by decide) _ _ _ _ T4
  have b43 := M4 3 (by decide) (by decide) (by decide) _ _ _ _ T3
  rw [hC.symm 4 3] at b43
  have H2 : r 1 * (4 * d ^ 2) + (r 2 * (4 * d ^ 2) + r 3 * C 0 3 + r 4 * C 0 4)
      < r 3 * C 2 3 + r 4 * C 2 4 := by rw [← hc]; linarith
  rcases le_total k3 k4 with h | h
  · exact core7 hd T3 T4 h r3 r4 r1 (rb := r 2) (by linarith) g4 b34 H2 (by rw [← hc]; linarith)
  · exact core7 hd T4 T3 h r4 r3 r1 (rb := r 2) (by linarith) g3 b43 (by linarith)
      (by rw [← hc]; linarith)

theorem conv_pos {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    0 < u * a + (1 - u) * b := by
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]; linarith
  · have := mul_pos h ha
    have := mul_nonneg (sub_nonneg.2 h1) hb.le
    linarith

/-- one-sided derivative test -/
theorem slope_nonneg {A Q e : ℝ} (he : 0 < e) (h : ∀ δ, 0 < δ → δ ≤ e → 0 ≤ 2 * δ * A + 2 * δ ^ 2 * Q) :
    0 ≤ A := by
  by_contra hA; push Not at hA
  have hQ : 0 < |Q| + 1 := by positivity
  set δ := min e (-A / (2 * (|Q| + 1))) with hδ
  have hδ0 : 0 < δ := lt_min he (div_pos (by linarith) (by positivity))
  have h1 := h δ hδ0 (min_le_left _ _)
  have h2 : δ * (2 * (|Q| + 1)) ≤ -A := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h3 : 0 ≤ A + δ * Q := by
    have : 0 ≤ (2 * δ) * (A + δ * Q) := by linarith [sq δ, (by ring : (2 * δ) * (A + δ * Q) = 2 * δ * A + 2 * δ ^ 2 * Q)]
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have h4 : δ * Q ≤ δ * |Q| := mul_le_mul_of_nonneg_left (le_abs_self Q) hδ0.le
  nlinarith

set_option maxHeartbeats 2000000 in
/-- closest points of two edges of a tetrahedron, in the form used by R2 (iii) -/
theorem closest {c12 c34 c13 c14 c23 c24 r1 r2 r3 r4 l : ℝ}
    (p13 : 0 < c13) (p14 : 0 < c14) (p23 : 0 < c23) (p24 : 0 < c24)
    (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3) (h4 : 0 < r4)
    (e1 : c12 * r2 + c13 * r3 + c14 * r4 = l) (e2 : c12 * r1 + c23 * r3 + c24 * r4 = l)
    (e3 : c13 * r1 + c23 * r2 + c34 * r4 = l) (e4 : c14 * r1 + c24 * r2 + c34 * r3 = l)
    (hneg : ∀ s u : ℝ, 0 < s * (u * c13 + (1 - u) * c14) + (1 - s) * (u * c23 + (1 - u) * c24)
      - s * (1 - s) * c12 - u * (1 - u) * c34) :
    ∃ s u : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ u ∧ u ≤ 1 ∧
      0 ≤ u * c13 + (1 - u) * c14 - (1 - s) * c12 ∧ 0 ≤ u * c23 + (1 - u) * c24 - s * c12 ∧
      0 ≤ s * c13 + (1 - s) * c23 - (1 - u) * c34 ∧ 0 ≤ s * c14 + (1 - s) * c24 - u * c34 := by
  let φ : ℝ × ℝ → ℝ := fun z => z.1 * (z.2 * c13 + (1 - z.2) * c14)
    + (1 - z.1) * (z.2 * c23 + (1 - z.2) * c24) - z.1 * (1 - z.1) * c12 - z.2 * (1 - z.2) * c34
  have hφ : Continuous φ := by fun_prop
  obtain ⟨⟨s, u⟩, hmem, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ⟨(0, 0), by simp⟩ hφ.continuousOn
  obtain ⟨⟨s0, s1⟩, ⟨u0, u1⟩⟩ := hmem
  simp only at s0 s1 u0 u1
  set T1 := u * c13 + (1 - u) * c14 - (1 - s) * c12 with hT1
  set T2 := u * c23 + (1 - u) * c24 - s * c12 with hT2
  set U3 := s * c13 + (1 - s) * c23 - (1 - u) * c34 with hU3
  set U4 := s * c14 + (1 - s) * c24 - u * c34 with hU4
  have hm : ∀ s' u', 0 ≤ s' → s' ≤ 1 → 0 ≤ u' → u' ≤ 1 → φ (s, u) ≤ φ (s', u') :=
    fun s' u' a b c d => hmin (Set.mk_mem_prod ⟨a, b⟩ ⟨c, d⟩)
  have A1 : s < 1 → 0 ≤ T1 - T2 := fun h => slope_nonneg (Q := c12) (sub_pos.2 h) fun δ hd he => by
    have := hm (s + δ) u (by linarith) (by linarith) u0 u1
    simp only [φ] at this; rw [hT1, hT2]; nlinarith [sq_nonneg δ, this]
  have A2 : 0 < s → 0 ≤ T2 - T1 := fun h => slope_nonneg (Q := c12) h fun δ hd he => by
    have := hm (s - δ) u (by linarith) (by linarith) u0 u1
    simp only [φ] at this; rw [hT1, hT2]; nlinarith [sq_nonneg δ, this]
  have A3 : u < 1 → 0 ≤ U3 - U4 := fun h => slope_nonneg (Q := c34) (sub_pos.2 h) fun δ hd he => by
    have := hm s (u + δ) s0 s1 (by linarith) (by linarith)
    simp only [φ] at this; rw [hU3, hU4]; nlinarith [sq_nonneg δ, this]
  have A4 : 0 < u → 0 ≤ U4 - U3 := fun h => slope_nonneg (Q := c34) h fun δ hd he => by
    have := hm s (u - δ) s0 s1 (by linarith) (by linarith)
    simp only [φ] at this; rw [hU3, hU4]; nlinarith [sq_nonneg δ, this]
  have hbal : r1 * T1 + r2 * T2 = r3 * U3 + r4 * U4 := by
    rw [hT1, hT2, hU3, hU4]
    linear_combination (-s) * e1 - (1 - s) * e2 + u * e3 + (1 - u) * e4
  have hposi : 0 < s * T1 + (1 - s) * T2 + u * U3 + (1 - u) * U4 := by
    have := hneg s u
    rw [hT1, hT2, hU3, hU4]; linarith
  refine ⟨s, u, s0, s1, u0, u1, ?_⟩
  have E1 : s = 1 → 0 < T1 := fun h => by
    have := conv_pos p13 p14 u0 u1; rw [hT1]; rw [h]; linarith
  have E2 : s = 0 → 0 < T2 := fun h => by
    have := conv_pos p23 p24 u0 u1; rw [hT2]; rw [h]; linarith
  have E3 : u = 1 → 0 < U3 := fun h => by
    have := conv_pos p13 p23 s0 s1; rw [hU3]; rw [h]; linarith
  have E4 : u = 0 → 0 < U4 := fun h => by
    have := conv_pos p14 p24 s0 s1; rw [hU4]; rw [h]; linarith
  have S : (0 < T1 ∧ 0 < T2) ∨ T1 = T2 := by
    rcases eq_or_lt_of_le s0 with h | h
    · left; have := E2 h.symm; have := A1 (by rw [← h]; norm_num); constructor <;> linarith
    · rcases eq_or_lt_of_le s1 with h' | h'
      · left; have := E1 h'; have := A2 h; constructor <;> linarith
      · right; linarith [A1 h', A2 h]
  have U : (0 < U3 ∧ 0 < U4) ∨ U3 = U4 := by
    rcases eq_or_lt_of_le u0 with h | h
    · left; have := E4 h.symm; have := A3 (by linarith); constructor <;> linarith
    · rcases eq_or_lt_of_le u1 with h' | h'
      · left; have := E3 h'; have := A4 h; constructor <;> linarith
      · right; linarith [A3 h', A4 h]
  rcases S with ⟨a, b⟩ | a <;> rcases U with ⟨c, d⟩ | c
  · exact ⟨a.le, b.le, c.le, d.le⟩
  · have : 0 < (r3 + r4) * U3 := by rw [← c] at hbal; nlinarith [mul_pos h1 a, mul_pos h2 b]
    have := (mul_pos_iff_of_pos_left (by linarith)).1 this
    exact ⟨a.le, b.le, this.le, (by linarith)⟩
  · have : 0 < (r1 + r2) * T1 := by rw [← a] at hbal; nlinarith [mul_pos h3 c, mul_pos h4 d]
    have := (mul_pos_iff_of_pos_left (by linarith)).1 this
    exact ⟨this.le, (by linarith), c.le, d.le⟩
  · have hb : (r1 + r2) * T1 = (r3 + r4) * U3 := by rw [← a, ← c] at hbal; linarith
    have hp : 0 < T1 + U3 := by rw [← a, ← c] at hposi; linarith
    have ht : 0 < T1 := by
      by_contra h; push Not at h
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ r1 + r2) h
      have := mul_pos (by linarith : 0 < r3 + r4) (by linarith : 0 < U3); linarith
    have hu : 0 < U3 := by
      have := mul_pos (by linarith : 0 < r1 + r2) ht
      have h5 : 0 < (r3 + r4) * U3 := by linarith
      exact (mul_pos_iff_of_pos_left (by linarith)).1 h5
    exact ⟨ht.le, (by linarith), hu.le, (by linarith)⟩

set_option maxHeartbeats 2000000 in
/-- R2 (iii) -/
theorem rule2iii (hC : SymZero C) {p q r : Fin 5 → ℝ} {l m n : ℝ}
    (hp : Ess C {0, 1, 2} p l) (hq : Ess C {0, 3, 4} q m) (hr : Ess C {1, 2, 3, 4} r n) : False := by
  have e1 := hr.eq 1 (by decide); have e2 := hr.eq 2 (by decide)
  have e3 := hr.eq 3 (by decide); have e4 := hr.eq 4 (by decide)
  rw [Fin.sum_univ_five, hr.zero 0 (by decide), hC.diag] at e1 e2 e3 e4
  rw [hC.symm 2 1] at e2
  rw [hC.symm 3 1, hC.symm 3 2] at e3
  rw [hC.symm 4 1, hC.symm 4 2, hC.symm 4 3] at e4
  obtain ⟨s, u, s0, s1, u0, u1, t1, t2, t3, t4⟩ := closest
    (hr.pair_pos hC (i := 1) (j := 3) (by decide) (by decide) (by decide))
    (hr.pair_pos hC (i := 1) (j := 4) (by decide) (by decide) (by decide))
    (hr.pair_pos hC (i := 2) (j := 3) (by decide) (by decide) (by decide))
    (hr.pair_pos hC (i := 2) (j := 4) (by decide) (by decide) (by decide))
    (hr.pos 1 (by decide)) (hr.pos 2 (by decide)) (hr.pos 3 (by decide)) (hr.pos 4 (by decide))
    (c12 := C 1 2) (c34 := C 3 4) (l := n)
    (by linarith) (by linarith) (by linarith) (by linarith) (by
      intro s u
      have := hr.neg ![0, s, 1 - s, -u, -(1 - u)] (fun i hi => by
          fin_cases i <;> first | rfl | exact absurd hi (by decide))
        (by simp [Fin.sum_univ_five]; ring) (fun e => by
          have h1 := congrFun e 1; have h2 := congrFun e 2
          simp at h1 h2; rw [h1] at h2; linarith)
      unfold B at this
      simp only [Fin.sum_univ_five, hC.diag, hC.symm 2 1, hC.symm 3 1, hC.symm 3 2, hC.symm 4 1,
        hC.symm 4 2, hC.symm 4 3] at this
      simp at this
      nlinarith)
  have p1 := hp.eq 1 (by decide); have p2 := hp.eq 2 (by decide)
  have p3 := hp.lt 3 (by decide); have p4 := hp.lt 4 (by decide)
  have q1 := hq.lt 1 (by decide); have q2 := hq.lt 2 (by decide)
  have q3 := hq.eq 3 (by decide); have q4 := hq.eq 4 (by decide)
  rw [Fin.sum_univ_five, hp.zero 3 (by decide), hp.zero 4 (by decide)] at p1 p2 p3 p4
  rw [Fin.sum_univ_five, hq.zero 1 (by decide), hq.zero 2 (by decide)] at q1 q2 q3 q4
  rw [hC.diag] at p1 p2 q3 q4
  rw [hC.symm 1 0] at p1 q1
  rw [hC.symm 2 0, hC.symm 2 1] at p2
  rw [hC.symm 2 0] at q2
  rw [hC.symm 3 0] at p3 q3
  rw [hC.symm 4 0] at p4 q4
  rw [hC.symm 3 1, hC.symm 3 2] at p3
  rw [hC.symm 4 1, hC.symm 4 2] at p4
  rw [hC.symm 4 3] at q4
  have pp0 := hp.pos 0 (by decide); have qq0 := hq.pos 0 (by decide)
  have pp1 := hp.pos 1 (by decide); have pp2 := hp.pos 2 (by decide)
  have qq3 := hq.pos 3 (by decide); have qq4 := hq.pos 4 (by decide)
  set Δ := s * C 0 1 + (1 - s) * C 0 2 - u * C 0 3 - (1 - u) * C 0 4 with hΔ
  have D1 : 0 < p 0 * Δ := by
    have a : u * (C 0 3 * p 0 + C 1 3 * p 1 + C 2 3 * p 2)
        + (1 - u) * (C 0 4 * p 0 + C 1 4 * p 1 + C 2 4 * p 2) < l := by
      have x3 : C 0 3 * p 0 + C 1 3 * p 1 + C 2 3 * p 2 < l := by linarith
      have x4 : C 0 4 * p 0 + C 1 4 * p 1 + C 2 4 * p 2 < l := by linarith
      rcases eq_or_lt_of_le u0 with h | h
      · rw [← h]; linarith
      · nlinarith [mul_lt_mul_of_pos_left x3 h, mul_le_mul_of_nonneg_left x4.le (sub_nonneg.2 u1)]
    have b : s * (C 0 1 * p 0 + C 1 2 * p 2) + (1 - s) * (C 0 2 * p 0 + C 1 2 * p 1) = l := by
      linear_combination s * p1 + (1 - s) * p2
    have c1 := mul_nonneg pp1.le t1; have c2 := mul_nonneg pp2.le t2
    rw [hΔ]; nlinarith
  have D2 : q 0 * Δ < 0 := by
    have a : s * (C 0 1 * q 0 + C 1 3 * q 3 + C 1 4 * q 4)
        + (1 - s) * (C 0 2 * q 0 + C 2 3 * q 3 + C 2 4 * q 4) < m := by
      have x3 : C 0 1 * q 0 + C 1 3 * q 3 + C 1 4 * q 4 < m := by linarith
      have x4 : C 0 2 * q 0 + C 2 3 * q 3 + C 2 4 * q 4 < m := by linarith
      rcases eq_or_lt_of_le s0 with h | h
      · rw [← h]; linarith
      · nlinarith [mul_lt_mul_of_pos_left x3 h, mul_le_mul_of_nonneg_left x4.le (sub_nonneg.2 s1)]
    have b : u * (C 0 3 * q 0 + C 3 4 * q 4) + (1 - u) * (C 0 4 * q 0 + C 3 4 * q 3) = m := by
      linear_combination u * q3 + (1 - u) * q4
    have c1 := mul_nonneg qq3.le t3; have c2 := mul_nonneg qq4.le t4
    rw [hΔ]; nlinarith
  have := (mul_pos_iff_of_pos_left pp0).1 D1
  have := mul_pos qq0 this
  linarith

end SymNets
