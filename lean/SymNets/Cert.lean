import SymNets.Search

/-! # Certificates (rational numbers) for the stable supports of an explicit network -/
open Finset
namespace SymNets
variable {n : ℕ}

/-- vector from a list -/
def vec (l : List ℚ) (i : Fin n) : ℚ := l.getD i.val 0

/-- `W_ij = c_ij / D - 1` off the diagonal, `0` on it -/
def net (D : ℤ) (C : List (List ℤ)) (i j : Fin n) : ℚ :=
  if i = j then 0 else ((C.getD i.val []).getD j.val 0 : ℚ) / D - 1

def toR (W : Fin n → Fin n → ℚ) (i j : Fin n) : ℝ := (W i j : ℝ)

/-- positive certificate: fixed point `x`, and `I - W = eps I + ∑ d_k l_k l_k'` on the support -/
def StCert (W : Fin n → Fin n → ℚ) (s : Finset (Fin n)) (x : Fin n → ℚ) (eps : ℚ)
    (d : Fin n → ℚ) (L : Fin n → Fin n → ℚ) : Prop :=
  s.Nonempty ∧ (∀ i ∈ s, 0 < x i) ∧ (∀ i, i ∉ s → x i = 0) ∧ (∀ i ∈ s, x i = ∑ j, W i j * x j + 1) ∧
  (∀ k, k ∉ s → ∑ j, W k j * x j + 1 < 0) ∧ 0 < eps ∧ (∀ k, 0 ≤ d k) ∧
  ∀ i ∈ s, ∀ j ∈ s, (if i = j then 1 else 0) - W i j
    = eps * (if i = j then 1 else 0) + ∑ k, d k * (L k i * L k j)

theorem StCert.stable {W : Fin n → Fin n → ℚ} {s : Finset (Fin n)} {x : Fin n → ℚ} {eps : ℚ}
    {d : Fin n → ℚ} {L : Fin n → Fin n → ℚ} (h : StCert W s x eps d L) : Stable (toR W) s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h0, fun i => (x i : ℝ), fun i hi => by have := h1 i hi; beta_reduce; exact_mod_cast this,
    fun i hi => by have := h2 i hi; beta_reduce; exact_mod_cast this,
    fun i hi => by have := h3 i hi; unfold toR; beta_reduce; exact_mod_cast this,
    fun i hi => by have := h4 i hi; unfold toR; beta_reduce; exact_mod_cast this, fun v hv hne => ?_⟩
  have e1 : ∀ i j, v i * v j * ((if i = j then 1 else 0) - (W i j : ℝ))
      = v i * v j * (eps * (if i = j then 1 else 0) + ∑ k, (d k : ℝ) * (L k i * L k j)) := by
    intro i j
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · congr 1
        have := h7 i hi j hj
        split_ifs at this ⊢ <;> exact_mod_cast this
      · rw [hv j hj]; ring
    · rw [hv i hi]; ring
  have e2 : ∑ i, v i * (v i - ∑ j, toR W i j * v j)
      = ∑ i, ∑ j, v i * v j * ((if i = j then 1 else 0) - (W i j : ℝ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun j _ => by unfold toR; ring
  have e3 : ∑ i, ∑ j, v i * v j * ((eps : ℝ) * (if i = j then 1 else 0)
      + ∑ k, (d k : ℝ) * (L k i * L k j))
      = eps * ∑ i, v i ^ 2 + ∑ k, (d k : ℝ) * (∑ i, L k i * v i) ^ 2 := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp; ring
    · have : ∀ k, (d k : ℝ) * (∑ i, (L k i : ℝ) * v i) ^ 2
          = ∑ i, ∑ j, v i * v j * ((d k : ℝ) * (L k i * L k j)) := by
        intro k
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [this, Finset.mul_sum]
      rw [Finset.sum_comm (s := (univ : Finset (Fin n))) (t := univ)
        (f := fun k i => ∑ j, v i * v j * ((d k : ℝ) * (L k i * L k j)))]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [e2, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e1 i j, e3]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have p1 : 0 < ∑ i, v i ^ 2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, mem_univ _, by have : v i ≠ 0 := hi; positivity⟩
  have p2 : 0 ≤ ∑ k, (d k : ℝ) * (∑ i, L k i * v i) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast h6 k) (sq_nonneg _)
  have p3 : (0 : ℝ) < eps := by exact_mod_cast h5
  have := mul_pos p3 p1
  linarith

/-- the form is not positive definite on `s` -/
def NegCert (W : Fin n → Fin n → ℚ) (s : Finset (Fin n)) (v : Fin n → ℚ) : Prop :=
  (∀ i, i ∉ s → v i = 0) ∧ (∃ i, v i ≠ 0) ∧ ∑ i, v i * (v i - ∑ j, W i j * v j) ≤ 0

theorem NegCert.not_stable {W : Fin n → Fin n → ℚ} {s : Finset (Fin n)} {v : Fin n → ℚ}
    (h : NegCert W s v) : ¬ Stable (toR W) s := by
  rintro ⟨_, x, _, _, _, _, hpd⟩
  obtain ⟨h1, ⟨i, hi⟩, h2⟩ := h
  have := hpd (fun i => (v i : ℝ)) (fun i hi => by exact_mod_cast h1 i hi)
    (fun e => hi (by have := congrFun e i; simp only [Pi.zero_apply] at this; exact_mod_cast this))
  have h3 : ∑ i, (v i : ℝ) * ((v i : ℝ) - ∑ j, toR W i j * v j) ≤ 0 := by
    unfold toR; exact_mod_cast h2
  linarith

/-- the solution of the linear system on `s` is not a stable fixed point -/
def BadCert (W : Fin n → Fin n → ℚ) (s : Finset (Fin n)) (y : Fin n → ℚ) : Prop :=
  (∀ i, i ∉ s → y i = 0) ∧ (∀ i ∈ s, y i = ∑ j, W i j * y j + 1) ∧
  ((∃ i ∈ s, y i ≤ 0) ∨ ∃ k, k ∉ s ∧ 0 ≤ ∑ j, W k j * y j + 1)

theorem BadCert.not_stable {W : Fin n → Fin n → ℚ} {s : Finset (Fin n)} {y : Fin n → ℚ}
    (h : BadCert W s y) : ¬ Stable (toR W) s := by
  rintro ⟨_, x, hpos, hz, heq, hlt, hpd⟩
  obtain ⟨h1, h2, h3⟩ := h
  have hxy : ∀ i, x i = y i := by
    by_contra hne
    have := hpd (fun i => x i - y i) (fun i hi => by simp [hz i hi, h1 i hi]) (fun e => hne fun i => by
      have := congrFun e i; simp at this; linarith)
    have h0 : ∑ i, (x i - y i) * ((x i - y i) - ∑ j, toR W i j * (x j - y j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ s
      · have a := heq i hi
        have b : (y i : ℝ) = ∑ j, toR W i j * y j + 1 := by unfold toR; exact_mod_cast h2 i hi
        have c : ∑ j, toR W i j * (x j - y j) = ∑ j, toR W i j * x j - ∑ j, toR W i j * y j := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [c]; rw [show x i - y i - (∑ j, toR W i j * x j - ∑ j, toR W i j * (y j : ℝ)) = 0 by
          linarith]; ring
      · rw [hz i hi, h1 i hi]; simp
    linarith
  rcases h3 with ⟨i, hi, h⟩ | ⟨k, hk, h⟩
  · have := hpos i hi; rw [hxy] at this
    have h' : (y i : ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  · have := hlt k hk
    simp_rw [hxy] at this
    have h' : 0 ≤ ∑ j, toR W k j * (y j : ℝ) + 1 := by unfold toR; exact_mod_cast h
    linarith

/-- certificate for one support -/
inductive Cert
  | st (x : List ℚ) (eps : ℚ) (d : List ℚ) (L : List (List ℚ))
  | neg (v : List ℚ)
  | bad (y : List ℚ)
  | cmp (m : ℕ)

def Cert.Ok (W : Fin n → Fin n → ℚ) (l : List ℕ) (m : ℕ) : Cert → Prop
  | .st x eps d L => m ∈ l ∧ StCert W (sup n m) (vec x) eps (vec d) fun k => vec (L.getD k.val [])
  | .neg v => m ∉ l ∧ NegCert W (sup n m) (vec v)
  | .bad y => m ∉ l ∧ BadCert W (sup n m) (vec y)
  | .cmp t => m ∉ l ∧ t ∈ l ∧ (sup n m ⊂ sup n t ∨ sup n t ⊂ sup n m)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
instance (W : Fin n → Fin n → ℚ) (l : List ℕ) (m : ℕ) (c : Cert) : Decidable (c.Ok W l m) := by
  cases c <;> dsimp only [Cert.Ok] <;> (try unfold StCert) <;> (try unfold NegCert) <;>
    (try unfold BadCert) <;> infer_instance

/-- `cs` lists one certificate for each code `0 < m < 2^n` -/
def Good (n : ℕ) (W : Fin n → Fin n → ℚ) (l : List ℕ) (cs : List Cert) : Prop :=
  (∀ i j, W i j = W j i) ∧ (∀ i, W i i = 0) ∧ (∀ m ∈ l, 0 < m ∧ m < 2 ^ n) ∧
  ∀ m < 2 ^ n, 0 < m → (cs.getD (m - 1) (.cmp 0)).Ok W l m

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
instance (W : Fin n → Fin n → ℚ) (l : List ℕ) (cs : List Cert) : Decidable (Good n W l cs) := by
  unfold Good; infer_instance

theorem Good.realises {W : Fin n → Fin n → ℚ} {l : List ℕ} {cs : List Cert} (h : Good n W l cs)
    (hsup : ∀ σ : Finset (Fin n), ∃ m < 2 ^ n, sup n m = σ) :
    SymZero (toR W) ∧ Realises (toR W) (fam n l) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hW : SymZero (toR W) := ⟨fun i j => by unfold toR; rw [h1], fun i => by unfold toR; rw [h2]; simp⟩
  have hs : ∀ m ∈ l, Stable (toR W) (sup n m) := by
    intro m hm
    have := h4 m (h3 m hm).2 (h3 m hm).1
    revert this
    cases cs.getD (m - 1) (.cmp 0) <;> intro this
    · exact this.2.stable
    · exact absurd hm this.1
    · exact absurd hm this.1
    · exact absurd hm this.1
  refine ⟨hW, fun σ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨m, hm, rfl⟩ := mem_fam.1 h; exact hs m hm
  · obtain ⟨m, hm, rfl⟩ := hsup σ
    have h0 : 0 < m := by
      by_contra h0
      have h0 : m = 0 := by omega
      obtain ⟨i, hi⟩ := h.1
      rw [mem_sup, h0] at hi; simp at hi
    have := h4 m hm h0
    revert this
    cases cs.getD (m - 1) (.cmp 0) with
    | st => intro this; exact mem_fam.2 ⟨m, this.1, rfl⟩
    | neg => intro this; exact absurd h this.2.not_stable
    | bad => intro this; exact absurd h this.2.not_stable
    | cmp t =>
      rintro ⟨_, ht, h' | h'⟩
      · exact (antichain hW h (hs t ht) h').elim
      · exact (antichain hW (hs t ht) h h').elim
end SymNets
