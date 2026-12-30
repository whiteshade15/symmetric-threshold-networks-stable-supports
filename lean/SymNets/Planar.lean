import Mathlib

/-! # Planar coordinates: real-number lemmas used by R5, R6, R7 -/
namespace SymNets

/-- Coordinates of the third vertex `x = (s,h)` of an acute triangle with base `(-d,0),(d,0)`;
`k` is the height of the circumcentre, `px` the barycentric weight of `x`. -/
structure Tri (d a b s h k px : ℝ) : Prop where
  ha : a = (s + d) ^ 2 + h ^ 2
  hb : b = (s - d) ^ 2 + h ^ 2
  h0 : 0 < h
  k0 : 0 < k
  s1 : -d < s
  s2 : s < d
  hk : px * h = k
  h2 : h ^ 2 = 2 * h * k + d ^ 2 - s ^ 2

theorem Tri.h_gt {d a b s h k px : ℝ} (t : Tri d a b s h k px) : 2 * k < h := by
  have := mul_pos (sub_pos.2 t.s2) (by linarith [t.s1] : 0 < d + s)
  by_contra hc; push Not at hc
  nlinarith [t.h2, t.h0, mul_le_mul_of_nonneg_left hc t.h0.le]

/-- existence of the coordinates -/
theorem exists_tri {d a b c l p1 p2 px : ℝ} (hd : 0 < d) (hc : c = 4 * d ^ 2)
    (h1 : 0 < p1) (h2 : 0 < p2) (hx : 0 < px) (g1 : p1 < 1 / 2) (g2 : p2 < 1 / 2) (gx : px < 1 / 2)
    (hs : p1 + p2 + px = 1) (e1 : p2 * c + px * a = l) (e2 : p1 * c + px * b = l)
    (e3 : p1 * a + p2 * b = l) : ∃ s h k, Tri d a b s h k px := by
  have hc0 : 0 < c := by rw [hc]; positivity
  -- l (1 - 2 p1) = 2 p2 px b, etc.
  have f1 : l * (1 - 2 * p1) = 2 * p2 * px * b := by
    linear_combination (p1 * e1 - p2 * e2 - px * e3) - l * hs
  have f2 : l * (1 - 2 * p2) = 2 * p1 * px * a := by
    linear_combination (p2 * e2 - p1 * e1 - px * e3) - l * hs
  have fx : l * (1 - 2 * px) = 2 * p1 * p2 * c := by
    linear_combination (px * e3 - p1 * e1 - p2 * e2) - l * hs
  have hl : 0 < l := by
    have : 0 < l * (1 - 2 * px) := by rw [fx]; positivity
    exact (mul_pos_iff_of_pos_right (by linarith)).1 this
  set K := l / (2 * p1 * p2 * px) with hK
  have hK0 : 0 < K := by positivity
  have ea : a = K * (p2 * (1 - 2 * p2)) := by rw [hK]; field_simp; linarith
  have eb : b = K * (p1 * (1 - 2 * p1)) := by rw [hK]; field_simp; linarith
  have ec : c = K * (px * (1 - 2 * px)) := by rw [hK]; field_simp; linarith
  have q1 : 0 < 1 - 2 * p1 := by linarith
  have q2 : 0 < 1 - 2 * p2 := by linarith
  have qx : 0 < 1 - 2 * px := by linarith
  have epx : px = 1 - p1 - p2 := by linarith
  have u1 : c + a - b = K * ((1 - 2 * p2) * (1 - 2 * px)) := by rw [ea, eb, ec, epx]; ring
  have u2 : c + b - a = K * ((1 - 2 * p1) * (1 - 2 * px)) := by rw [ea, eb, ec, epx]; ring
  have ux : a + b - c = K * ((1 - 2 * p1) * (1 - 2 * p2)) := by rw [ea, eb, ec, epx]; ring
  have v1 : 0 < c + a - b := by rw [u1]; positivity
  have v2 : 0 < c + b - a := by rw [u2]; positivity
  have vx : 0 < a + b - c := by rw [ux]; positivity
  set s := (a - b) / (4 * d) with hsd
  have hs4 : 4 * d * s = a - b := by rw [hsd]; field_simp
  set H := a - (s + d) ^ 2 with hH
  have hH4 : 4 * c * H = K ^ 2 * ((1 - 2 * p1) * (1 - 2 * p2) * (1 - 2 * px)) := by
    have t1 : 4 * c * H = (c + a - b) * (c + b - a) + (c + b - a) * (a + b - c)
        + (a + b - c) * (c + a - b) := by
      rw [hH, hc]; linear_combination (-(4 * d * s) - (a - b) - 8 * d ^ 2) * hs4
    rw [t1, u1, u2, ux, epx]; ring
  have hH0 : 0 < H := by
    have : 0 < 4 * c * H := by rw [hH4]; positivity
    exact (mul_pos_iff_of_pos_right (by positivity)).1 (by linarith : 0 < H * (4 * c))
  have hsq : Real.sqrt H ^ 2 = H := Real.sq_sqrt hH0.le
  have hh := Real.sqrt_pos.2 hH0
  set h := Real.sqrt H with hhdef
  refine ⟨s, h, (a + b - c) / (4 * h), ⟨?_, ?_, hh, by positivity, ?_, ?_, ?_, ?_⟩⟩
  · rw [hsq, hH]; ring
  · rw [hsq, hH]; linear_combination hs4
  · have : 0 < 4 * d * (s + d) := by linarith
    have := (mul_pos_iff_of_pos_right (by positivity : 0 < 4 * d)).1 (by linarith : 0 < (s + d) * (4 * d))
    linarith
  · have : 0 < 4 * d * (d - s) := by linarith
    have := (mul_pos_iff_of_pos_right (by positivity : 0 < 4 * d)).1 (by linarith : 0 < (d - s) * (4 * d))
    linarith
  · rw [eq_div_iff (by positivity)]
    have : c * (px * h * (4 * h)) = c * (a + b - c) := by
      have : c * (px * h * (4 * h)) = px * (4 * c * H) := by rw [← hsq]; ring
      rw [this, hH4, ux]; conv_rhs => rw [ec]
      ring
    exact mul_left_cancel₀ hc0.ne' this
  · have : 2 * h * ((a + b - c) / (4 * h)) = (a + b - c) / 2 := by field_simp; ring
    rw [this, hsq, hH, hc]; linear_combination (-1 / 2 : ℝ) * hs4

/-- Lemma M -/
theorem Tri.bound {d a b c s h k px p1 p2 l : ℝ} (t : Tri d a b s h k px) (hc : c = 4 * d ^ 2)
    (hd : 0 < d) (hs : p1 + p2 + px = 1) (e1 : p2 * c + px * a = l) (e2 : p1 * c + px * b = l)
    (e3 : p1 * a + p2 * b = l) {a' b' s' h' k' px' D : ℝ} (t' : Tri d a' b' s' h' k' px')
    (hlt : p1 * a' + p2 * b' + px * D < l) :
    k * D < k * ((s - s') ^ 2 + h ^ 2 + h' ^ 2) - 2 * h * h' * k' := by
  have e4 : (p1 - p2) * d = px * s := by
    have : 4 * d * ((p1 - p2) * d) = 4 * d * (px * s) := by
      linear_combination (e2 - e1) * (1 : ℝ) + px * t.ha - px * t.hb - (p1 - p2) * hc
    exact mul_left_cancel₀ (by positivity) this
  have m := mul_lt_mul_of_pos_left hlt t.h0
  have m1 : h * (p1 * a' + p2 * b') = (h - k) * (s' ^ 2 + d ^ 2 + h' ^ 2) + 2 * s * s' * k := by
    rw [t'.ha, t'.hb]
    linear_combination (h * (s' ^ 2 + d ^ 2 + h' ^ 2)) * hs + (2 * h * s') * e4
      + (2 * s * s' - (s' ^ 2 + d ^ 2 + h' ^ 2)) * t.hk
  have m2 : h * l = (h - k) * (s ^ 2 + d ^ 2 + h ^ 2) + 2 * s * s * k := by
    rw [← e3, t.ha, t.hb]
    linear_combination (h * (s ^ 2 + d ^ 2 + h ^ 2)) * hs + (2 * h * s) * e4
      + (2 * s * s - (s ^ 2 + d ^ 2 + h ^ 2)) * t.hk
  have m3 : h * (px * D) = k * D := by linear_combination D * t.hk
  have : k * D < (h - k) * (s ^ 2 + d ^ 2 + h ^ 2) + 2 * s * s * k
      - ((h - k) * (s' ^ 2 + d ^ 2 + h' ^ 2) + 2 * s * s' * k) := by
    rw [← m1, ← m2, ← m3]; linarith
  have e : (h - k) * (s ^ 2 + d ^ 2 + h ^ 2) + 2 * s * s * k
      - ((h - k) * (s' ^ 2 + d ^ 2 + h' ^ 2) + 2 * s * s' * k)
      = k * ((s - s') ^ 2 + h ^ 2 + h' ^ 2) - 2 * h * h' * k' := by
    linear_combination h * t.h2 - h * t'.h2
  linarith

theorem Tri.q {d a b s h k px : ℝ} (t : Tri d a b s h k px) {k0 : ℝ} (h0 : 0 < k0) (hk0 : k0 ≤ k) :
    2 * k0 ^ 2 < h * k := by
  have h1 := mul_lt_mul_of_pos_right t.h_gt t.k0
  have h2 := pow_le_pow_left₀ h0.le hk0 2
  linarith [sq k, h1, h2, (by ring : 2 * k * k = 2 * k ^ 2)]

set_option maxHeartbeats 1000000 in
/-- Core of R5 and R6, `x` having the smallest `k`. `r0` is the weight of the base point `-d`. -/
theorem core56 {d a b s h k px a1 b1 s1 h1 k1 p1 a2 b2 s2 h2 k2 p2 r0 r r1 r2 D1 D2 L : ℝ}
    (hd : 0 < d)
    (t : Tri d a b s h k px) (t1 : Tri d a1 b1 s1 h1 k1 p1) (t2 : Tri d a2 b2 s2 h2 k2 p2)
    (k1m : k ≤ k1) (k2m : k ≤ k2)
    (hr0 : 0 ≤ r0) (hr : 0 < r) (hr1 : 0 < r1) (hr2 : 0 < r2) (hsum : r0 + r + r1 + r2 = 1)
    (b1' : k * D1 < k * ((s - s1) ^ 2 + h ^ 2 + h1 ^ 2) - 2 * h * h1 * k1)
    (b2' : k * D2 < k * ((s - s2) ^ 2 + h ^ 2 + h2 ^ 2) - 2 * h * h2 * k2)
    (rx : r0 * a + r1 * D1 + r2 * D2 = L)
    (ra : r * a + r1 * a1 + r2 * a2 ≤ L)
    (rb : r0 * (4 * d ^ 2) + r * b + r1 * b1 + r2 * b2 < L)
    (hcase : r0 = 0 ∨ r * a + r1 * a1 + r2 * a2 = L) : False := by
  set S := -r0 * d + r * s + r1 * s1 + r2 * s2 with hS
  set Q := r * (h * k) + r1 * (h1 * k1) + r2 * (h2 * k2) with hQ
  have kx : k * L < k * (r0 * a) + r1 * (k * ((s - s1) ^ 2 + h ^ 2 + h1 ^ 2) - 2 * h * h1 * k1)
      + r2 * (k * ((s - s2) ^ 2 + h ^ 2 + h2 ^ 2) - 2 * h * h2 * k2) := by
    rw [← rx]
    nlinarith [mul_lt_mul_of_pos_left b1' hr1, mul_lt_mul_of_pos_left b2' hr2]
  have ea := mul_le_mul_of_nonneg_left ra t.k0.le
  have eb := mul_lt_mul_of_pos_left rb t.k0
  have hr' : r = 1 - r0 - r1 - r2 := by linarith
  have I1 : k * ((d + s) * S) < h * k ^ 2 - h * Q := by
    have : k * (r0 * a) + r1 * (k * ((s - s1) ^ 2 + h ^ 2 + h1 ^ 2) - 2 * h * h1 * k1)
      + r2 * (k * ((s - s2) ^ 2 + h ^ 2 + h2 ^ 2) - 2 * h * h2 * k2) - k * (r * a + r1 * a1 + r2 * a2)
      = 2 * (h * k ^ 2 - h * Q - k * ((d + s) * S)) := by
      rw [hQ, hS, t.ha, t1.ha, t2.ha, hr']
      linear_combination k * t.h2
    linarith
  have I2 : k * ((s - d) * S) < h * k ^ 2 - h * Q := by
    have : k * (r0 * a) + r1 * (k * ((s - s1) ^ 2 + h ^ 2 + h1 ^ 2) - 2 * h * h1 * k1)
      + r2 * (k * ((s - s2) ^ 2 + h ^ 2 + h2 ^ 2) - 2 * h * h2 * k2)
      - k * (r0 * (4 * d ^ 2) + r * b + r1 * b1 + r2 * b2)
      = 2 * (h * k ^ 2 - h * Q - k * ((s - d) * S)) := by
      rw [hQ, hS, t.ha, t.hb, t1.hb, t2.hb, hr']
      linear_combination k * t.h2
    linarith
  have q : 2 * k ^ 2 < h * k := t.q t.k0 le_rfl
  have q1 : 2 * k ^ 2 < h1 * k1 := t1.q t.k0 k1m
  have q2 : 2 * k ^ 2 < h2 * k2 := t2.q t.k0 k2m
  have hQ2 : 2 * k ^ 2 * (r + r1 + r2) < Q := by
    rw [hQ]; nlinarith [mul_lt_mul_of_pos_left q hr, mul_lt_mul_of_pos_left q1 hr1,
      mul_lt_mul_of_pos_left q2 hr2]
  have hds : 0 < d + s := by linarith [t.s1]
  have hsd : 0 < d - s := by linarith [t.s2]
  have fin : 1 / 2 ≤ r + r1 + r2 → h * k ^ 2 - h * Q < 0 := by
    intro hh
    have a1 : k ^ 2 ≤ 2 * k ^ 2 * (r + r1 + r2) := by nlinarith [sq_nonneg k]
    have : k ^ 2 < Q := lt_of_le_of_lt a1 hQ2
    nlinarith [t.h0]
  rcases hcase with h0 | hEq
  · have f := fin (by linarith)
    rcases le_total 0 S with hS0 | hS0
    · have := mul_nonneg t.k0.le (mul_nonneg hds.le hS0); linarith
    · have := mul_nonneg t.k0.le (mul_nonneg_of_nonpos_of_nonpos (by linarith : s - d ≤ 0) hS0)
      linarith
  · have hSpos : 0 < S := by
      rw [← hEq] at rb
      have : r0 * (4 * d ^ 2) + r * b + r1 * b1 + r2 * b2 - (r * a + r1 * a1 + r2 * a2)
          = -(4 * d * S) := by rw [hS, t.ha, t1.ha, t2.ha, t.hb, t1.hb, t2.hb]; ring
      have : 0 < S * (4 * d) := by linarith
      exact (mul_pos_iff_of_pos_right (by positivity)).1 this
    have : r0 * d < (r + r1 + r2) * d := by
      nlinarith [mul_lt_mul_of_pos_left t.s2 hr, mul_lt_mul_of_pos_left t1.s2 hr1,
        mul_lt_mul_of_pos_left t2.s2 hr2]
    have := lt_of_mul_lt_mul_right this hd.le
    have f := fin (by linarith)
    have := mul_pos t.k0 (mul_pos hds hSpos); linarith

/-- Core of R7, `x` having the smaller `k`; `w` is the weight of the neuron paired with the base
point `-d`, `rb` the weight of the base point `d`. -/
theorem core7 {d a b s h k px a1 b1 s1 h1 k1 p1 w rb r r1 D : ℝ} (hd : 0 < d)
    (t : Tri d a b s h k px) (t1 : Tri d a1 b1 s1 h1 k1 p1) (k1m : k ≤ k1)
    (hr : 0 < r) (hr1 : 0 < r1) (hw : 0 < w)
    (hsum : w + rb + r + r1 = 1) (g1 : r1 < 1 / 2)
    (hD : k * D < k * ((s - s1) ^ 2 + h ^ 2 + h1 ^ 2) - 2 * h * h1 * k1)
    (u3 : w * (4 * d ^ 2) + (rb * (4 * d ^ 2) + r * a + r1 * a1) < r * b + r1 * b1)
    (ux : w * a + (rb * (4 * d ^ 2) + r * a + r1 * a1) < rb * b + r1 * D) : False := by
  have hds : 0 < d + s := by linarith [t.s1]
  have S1 : r * s + r1 * s1 < -(d * (w + rb)) := by
    rw [t.ha, t1.ha, t.hb, t1.hb] at u3
    have : 0 < (-(d * (w + rb)) - (r * s + r1 * s1)) * (4 * d) := by linarith
    have := (mul_pos_iff_of_pos_right (by positivity)).1 this
    linarith
  have S2 : w + rb < r + r1 := by
    have e1 := mul_lt_mul_of_pos_left t.s1 hr
    have e2 := mul_lt_mul_of_pos_left t1.s1 hr1
    have : (w + rb) * d < (r + r1) * d := by linarith
    exact lt_of_mul_lt_mul_right this hd.le
  have m := mul_lt_mul_of_pos_left ux t.k0
  have m1 := mul_lt_mul_of_pos_left hD hr1
  have hrb : rb = 1 - w - r - r1 := by linarith
  have key : 0 < h * k ^ 2 * (1 - 2 * w - 2 * r) - r1 * h * (h1 * k1)
      - k * (d + s) * (d - r1 * (d - s1)) := by
    have e : k * (rb * b) + r1 * (k * ((s - s1) ^ 2 + h ^ 2 + h1 ^ 2) - 2 * h * h1 * k1)
        - k * (w * a + (rb * (4 * d ^ 2) + r * a + r1 * a1))
        = 2 * (h * k ^ 2 * (1 - 2 * w - 2 * r) - r1 * h * (h1 * k1)
          - k * (d + s) * (d - r1 * (d - s1))) := by
      rw [t.ha, t1.ha, t.hb, hrb]
      linear_combination (k * (1 - 2 * w - 2 * r)) * t.h2
    linarith
  have q1 := t1.q t.k0 k1m
  have n1 := mul_lt_mul_of_pos_left q1 (mul_pos hr1 t.h0)
  have n2 : 0 < d - r1 * (d - s1) := by
    have e1 : d - s1 < 2 * d := by linarith [t1.s1]
    have e0 : 0 < d - s1 := by linarith [t1.s2]
    nlinarith
  have n3 := mul_pos (mul_pos t.k0 hds) n2
  have n4 : h * k ^ 2 * (1 - 2 * w - 2 * r - 2 * r1) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos t.h0 (pow_pos t.k0 2)) (by linarith)
  linarith

end SymNets
