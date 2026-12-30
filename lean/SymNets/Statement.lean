import SymNets.Main

/-! # The result in plain form

The statements `classification3`, `classification4`, `classification5` below use only the definitions
of this file (`IsStableSupport`, `Realizable`, `families3/4/5`) and Mathlib. Neurons are numbered
from 0. -/
open Finset
namespace SymNets.Plain
variable {n : ℕ}

/-- `σ` is the support of a strictly stable fixed point of `x' = -x + [W x + θ]₊` -/
def IsStableSupport (W : Fin n → Fin n → ℝ) (θ : ℝ) (σ : Finset (Fin n)) : Prop :=
  ∃ x : Fin n → ℝ,
    (∀ i, x i = max 0 (∑ j, W i j * x j + θ)) ∧
    (∀ i, i ∈ σ ↔ x i ≠ 0) ∧
    (∀ i, i ∉ σ → ∑ j, W i j * x j + θ < 0) ∧
    (Matrix.of fun i j : σ => (if (i : Fin n) = j then (1:ℝ) else 0) - W i j).PosDef

/-- `F` is exactly the family of stable supports of some symmetric network with zero diagonal -/
def Realizable (F : Finset (Finset (Fin n))) : Prop :=
  ∃ (W : Fin n → Fin n → ℝ) (θ : ℝ), (∀ i j, W i j = W j i) ∧ (∀ i, W i i = 0) ∧ 0 < θ ∧
    ∀ σ, σ ∈ F ↔ IsStableSupport W θ σ

theorem quad (W : Fin n → Fin n → ℝ) (σ : Finset (Fin n)) (v : Fin n → ℝ) (hv : ∀ i, i ∉ σ → v i = 0) :
    ∑ i, v i * (v i - ∑ j, W i j * v j)
     = ∑ i : σ, v i * ∑ j : σ, ((if (i : Fin n) = j then (1:ℝ) else 0) - W i j) * v j := by
  have h1 : ∀ f : Fin n → ℝ, (∀ i, i ∉ σ → f i = 0) → ∑ i, f i = ∑ i : σ, f i := fun f hf => by
    rw [Finset.sum_coe_sort σ f]
    exact (Finset.sum_subset (Finset.subset_univ σ) (fun x _ hx => hf x hx)).symm
  rw [h1 _ (fun i hi => by rw [hv i hi, zero_mul])]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← h1 (fun j => ((if (i : Fin n) = j then (1:ℝ) else 0) - W i j) * v j)
    (fun j hj => by rw [hv j hj, mul_zero])]
  simp [sub_mul, Finset.sum_sub_distrib]

theorem pfs_iff [NeZero n] {W : Fin n → Fin n → ℝ} (hW : ∀ i j, W i j = W j i) {θ : ℝ} (hθ : 0 < θ)
    (σ : Finset (Fin n)) : IsStableSupport W θ σ ↔ SymNets.Stable W σ := by
  constructor
  · rintro ⟨x, h1, h2, h3, h4⟩
    have h0 : ∀ i, i ∉ σ → x i = 0 := fun i hi => by
      by_contra h; exact hi ((h2 i).2 h)
    have hp : ∀ i ∈ σ, 0 < x i := fun i hi =>
      lt_of_le_of_ne (by rw [h1 i]; exact le_max_left _ _) (Ne.symm ((h2 i).1 hi))
    have hs : ∀ i, ∑ j, W i j * (x j / θ) = (∑ j, W i j * x j) / θ := fun i => by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    refine ⟨?_, fun i => x i / θ, fun i hi => div_pos (hp i hi) hθ, fun i hi => by simp [h0 i hi],
      fun i hi => ?_, fun k hk => ?_, fun v hv hne => ?_⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have := h3 0 (by simp)
      simp [h0] at this; linarith
    · have e := h1 i; have p := hp i hi
      rw [hs i]
      have : x i = ∑ j, W i j * x j + θ := by
        rcases le_total (∑ j, W i j * x j + θ) 0 with h | h
        · rw [max_eq_left h] at e; linarith
        · rwa [max_eq_right h] at e
      field_simp; linarith
    · rw [hs k]; have := h3 k hk
      have h5 : (∑ j, W k j * x j) / θ + 1 = (∑ j, W k j * x j + θ) / θ := by field_simp
      rw [h5]; exact div_neg_of_neg_of_pos this hθ
    · rw [quad W σ v hv]
      have := (Matrix.posDef_iff_dotProduct_mulVec.1 h4).2 (x := fun i : σ => v i) (fun e => hne (by
        funext i; by_cases hi : i ∈ σ
        · exact congrFun e ⟨i, hi⟩
        · exact hv i hi))
      simpa [dotProduct, Matrix.mulVec] using this
  · rintro ⟨_, x, h1, h2, h3, h4, h5⟩
    have hs : ∀ i, ∑ j, W i j * (θ * x j) = θ * ∑ j, W i j * x j := fun i => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    refine ⟨fun i => θ * x i, fun i => ?_, fun i => ?_, fun k hk => ?_, ?_⟩
    · rw [hs i]
      by_cases hi : i ∈ σ
      · have : θ * ∑ j, W i j * x j + θ = θ * x i := by rw [h3 i hi]; ring
        rw [this, max_eq_right (mul_pos hθ (h1 i hi)).le]
      · have : θ * ∑ j, W i j * x j + θ = θ * (∑ j, W i j * x j + 1) := by ring
        beta_reduce; rw [this, h2 i hi, mul_zero, max_eq_left (mul_neg_of_pos_of_neg hθ (h4 i hi)).le]
    · by_cases hi : i ∈ σ
      · simp [hi, hθ.ne', (h1 i hi).ne']
      · simp [hi, h2 i hi]
    · rw [hs k]
      have : θ * ∑ j, W k j * x j + θ = θ * (∑ j, W k j * x j + 1) := by ring
      rw [this]; exact mul_neg_of_pos_of_neg hθ (h4 k hk)
    · refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun w hw => ?_⟩
      · ext i j
        simp [Matrix.conjTranspose_apply, hW (j : Fin n) i, eq_comm]
      · let v : Fin n → ℝ := fun i => if h : i ∈ σ then w ⟨i, h⟩ else 0
        have hv : ∀ i, i ∉ σ → v i = 0 := fun i hi => by simp [v, hi]
        have hvw : ∀ i : σ, v i = w i := fun i => by simp [v]
        have := h5 v hv (fun e => hw (by funext i; rw [← hvw i, e]; rfl))
        rw [quad W σ v hv] at this
        simpa [dotProduct, Matrix.mulVec, hvw] using this

theorem real_iff [NeZero n] (F : Finset (Finset (Fin n))) :
    Realizable F ↔ ∃ W : Fin n → Fin n → ℝ, SymNets.SymZero W ∧ SymNets.Realises W F := by
  constructor
  · rintro ⟨W, θ, a, b, c, d⟩
    exact ⟨W, ⟨a, b⟩, fun σ => (d σ).trans (pfs_iff a c σ)⟩
  · rintro ⟨W, ⟨a, b⟩, d⟩
    exact ⟨W, 1, a, b, one_pos, fun σ => (d σ).trans (pfs_iff a one_pos σ).symm⟩

theorem unique_of {cls : List (List ℕ)} {L : List (List (Finset (Fin n)))}
    (hL : cls.map (SymNets.fam n) = L.map List.toFinset)
    (hd : ∀ {i j : ℕ}, i < cls.length → j < cls.length → ∀ e : Equiv.Perm (Fin n),
      SymNets.fam n (cls.getD j []) = (SymNets.fam n (cls.getD i [])).image (Finset.image e) → i = j)
    (F : Finset (Finset (Fin n))) (hF : SymNets.Listed cls F) :
    ∃! k : Fin L.length, ∃ e : Equiv.Perm (Fin n), F = (L[k].toFinset).image (Finset.image e) := by
  have hlen : cls.length = L.length := by simpa using congrArg List.length hL
  have hg : ∀ k (h : k < cls.length) (h' : k < L.length), SymNets.fam n (cls.getD k []) = L[k].toFinset := by
    intro k h h'
    have := congrArg (fun l => l[k]?) hL
    rw [List.getD_eq_getElem _ _ h]
    simpa [h, h'] using this
  obtain ⟨l, hl, e, rfl⟩ := hF
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
  refine ⟨⟨k, hlen ▸ hk⟩, ⟨e, ?_⟩, ?_⟩
  · have := hg k hk (hlen ▸ hk); rw [List.getD_eq_getElem _ _ hk] at this
    rw [this]; rfl
  · rintro ⟨j, hj⟩ ⟨e', he'⟩
    have hj' : j < cls.length := hlen ▸ hj
    have h1 := hg k hk (hlen ▸ hk); have h2 := hg j hj' hj
    rw [List.getD_eq_getElem _ _ hk] at h1
    have he'' : (SymNets.fam n cls[k]).image (Finset.image e) = (L[j].toFinset).image (Finset.image e') := he'
    rw [← h2] at he''
    have : k = j := hd hk hj' (e'.symm * e) (by
      have := congrArg (Finset.image (Finset.image e'.symm)) he''
      rw [Finset.image_image, Finset.image_image] at this
      rw [List.getD_eq_getElem _ _ hk]
      have a : Finset.image (⇑e'.symm) ∘ Finset.image ⇑e' = id := by
        funext s; simp [Finset.image_image]
      have b : Finset.image (⇑e'.symm) ∘ Finset.image ⇑e = Finset.image ⇑(e'.symm * e) := by
        funext s; simp [Finset.image_image, Equiv.Perm.coe_mul]
      rw [a, b, Finset.image_id] at this
      exact this.symm)
    exact Fin.ext this.symm

theorem back_of {cls : List (List ℕ)} {L : List (List (Finset (Fin n)))}
    (hL : cls.map (SymNets.fam n) = L.map List.toFinset) (F : Finset (Finset (Fin n)))
    (h : ∃ k : Fin L.length, ∃ e : Equiv.Perm (Fin n), F = (L[k].toFinset).image (Finset.image e)) :
    SymNets.Listed cls F := by
  obtain ⟨k, e, rfl⟩ := h
  have : L[k].toFinset ∈ cls.map (SymNets.fam n) := by
    rw [hL]; exact List.mem_map_of_mem (List.getElem_mem k.2)
  obtain ⟨l, hl, h⟩ := List.mem_map.1 this
  exact ⟨l, hl, e, by rw [h]⟩

/-- the families of realizations.txt, neurons 0..2 -/
def families3 : List (List (Finset (Fin 3))) := [
  [],
  [{1}],
  [{1, 2}],
  [{0, 1, 2}],
  [{0, 1}, {2}],
  [{0, 2}, {1, 2}],
  [{0}, {1}, {2}]]

/-- the families of realizations.txt, neurons 0..3 -/
def families4 : List (List (Finset (Fin 4))) := [
  [],
  [{3}],
  [{2, 3}],
  [{1, 2, 3}],
  [{0, 1, 2, 3}],
  [{0}, {3}],
  [{0}, {2, 3}],
  [{0, 1, 2}, {3}],
  [{0, 2}, {1, 2}],
  [{0, 1}, {2, 3}],
  [{0, 1, 2}, {2, 3}],
  [{0, 1, 2}, {0, 2, 3}],
  [{0}, {2}, {1, 3}],
  [{0}, {1, 3}, {2, 3}],
  [{0, 1}, {1, 2}, {1, 3}],
  [{1, 2}, {0, 3}, {1, 3}],
  [{0}, {1}, {2}, {3}],
  [{0, 1}, {0, 2}, {1, 3}, {2, 3}]]

/-- the families of realizations.txt, neurons 0..4 -/
def families5 : List (List (Finset (Fin 5))) := [
  [],
  [{2}],
  [{1, 3}],
  [{1, 2, 3}],
  [{0, 2, 3, 4}],
  [{0, 1, 2, 3, 4}],
  [{2}, {3}],
  [{0}, {2, 4}],
  [{0, 1, 3}, {4}],
  [{1}, {0, 2, 3, 4}],
  [{0, 1}, {1, 4}],
  [{2, 3}, {1, 4}],
  [{2, 3}, {1, 2, 4}],
  [{0, 1}, {2, 3, 4}],
  [{0, 2}, {0, 1, 3, 4}],
  [{0, 1, 4}, {1, 3, 4}],
  [{0, 2, 3}, {0, 1, 4}],
  [{1, 2, 4}, {0, 2, 3, 4}],
  [{0, 1, 3, 4}, {1, 2, 3, 4}],
  [{0}, {2}, {3}],
  [{2}, {1, 3}, {4}],
  [{0}, {1}, {2, 3, 4}],
  [{1}, {0, 2}, {0, 3}],
  [{1}, {2, 3}, {0, 4}],
  [{2}, {1, 3}, {0, 1, 4}],
  [{1}, {0, 2, 4}, {0, 3, 4}],
  [{0, 2}, {0, 3}, {0, 4}],
  [{0, 2}, {0, 4}, {1, 4}],
  [{1, 3}, {0, 4}, {2, 4}],
  [{0, 1, 4}, {2, 4}, {3, 4}],
  [{1, 3}, {0, 2, 3}, {1, 4}],
  [{0, 1, 2}, {0, 3}, {1, 4}],
  [{0, 4}, {1, 2, 4}, {2, 3, 4}],
  [{1, 2, 3}, {1, 4}, {0, 2, 4}],
  [{2, 3}, {0, 1, 4}, {0, 3, 4}],
  [{1, 2}, {0, 1, 4}, {0, 2, 3, 4}],
  [{0, 2, 4}, {1, 2, 4}, {2, 3, 4}],
  [{0, 1, 2}, {0, 1, 4}, {0, 3, 4}],
  [{0, 2, 3}, {0, 1, 4}, {1, 2, 4}],
  [{0, 1, 4}, {1, 2, 4}, {0, 2, 3, 4}],
  [{0}, {1}, {3}, {2, 4}],
  [{0}, {1}, {2, 4}, {3, 4}],
  [{2}, {0, 4}, {1, 4}, {3, 4}],
  [{0}, {1, 2}, {2, 4}, {3, 4}],
  [{0, 1}, {0, 2}, {0, 3}, {0, 4}],
  [{0, 1}, {0, 3}, {0, 4}, {2, 4}],
  [{0, 3}, {1, 3}, {0, 4}, {1, 4}],
  [{0, 1}, {1, 2}, {2, 4}, {3, 4}],
  [{0, 1}, {0, 2, 3}, {1, 4}, {2, 4}],
  [{0, 2}, {2, 3}, {0, 1, 4}, {1, 3, 4}],
  [{1, 3}, {0, 2, 3}, {0, 4}, {1, 2, 4}],
  [{0, 2, 3}, {1, 2, 3}, {1, 4}, {0, 2, 4}],
  [{0, 1, 2}, {0, 2, 3}, {0, 1, 4}, {0, 3, 4}],
  [{0, 2, 3}, {1, 2, 3}, {0, 1, 4}, {0, 2, 4}],
  [{0}, {1}, {2}, {3}, {4}],
  [{0, 2}, {1, 2}, {3}, {0, 4}, {1, 4}],
  [{0, 2}, {1, 2}, {0, 3}, {1, 3}, {0, 4}],
  [{0, 1}, {0, 3}, {2, 3}, {1, 4}, {2, 4}],
  [{0, 2, 3}, {1, 2, 3}, {0, 1, 4}, {0, 2, 4}, {1, 3, 4}],
  [{0, 2}, {1, 2}, {2, 3}, {0, 4}, {1, 4}, {3, 4}]]

theorem corr3 : SymNets.D3.cls.map (SymNets.fam 3) = families3.map List.toFinset := by decide +kernel
theorem corr4 : SymNets.D4.cls.map (SymNets.fam 4) = families4.map List.toFinset := by decide +kernel
theorem corr5 : SymNets.D5.cls.map (SymNets.fam 5) = families5.map List.toFinset := by decide +kernel

/-- n = 3: `F` is realizable iff it is the image under a permutation of exactly one of the families above -/
theorem classification3 (F : Finset (Finset (Fin 3))) : Realizable F ↔
    ∃! k : Fin families3.length, ∃ e : Equiv.Perm (Fin 3), F = (families3[k].toFinset).image (Finset.image e) :=
  (real_iff F).trans ((SymNets.classification_three F).trans
    ⟨unique_of corr3 (fun hi hj e he => SymNets.distinct_three hi hj e he) F, fun h => back_of corr3 F h.exists⟩)
example : families3.length = 7 := rfl

/-- n = 4: `F` is realizable iff it is the image under a permutation of exactly one of the families above -/
theorem classification4 (F : Finset (Finset (Fin 4))) : Realizable F ↔
    ∃! k : Fin families4.length, ∃ e : Equiv.Perm (Fin 4), F = (families4[k].toFinset).image (Finset.image e) :=
  (real_iff F).trans ((SymNets.classification_four F).trans
    ⟨unique_of corr4 (fun hi hj e he => SymNets.distinct_four hi hj e he) F, fun h => back_of corr4 F h.exists⟩)
example : families4.length = 18 := rfl

/-- n = 5: `F` is realizable iff it is the image under a permutation of exactly one of the families above -/
theorem classification5 (F : Finset (Finset (Fin 5))) : Realizable F ↔
    ∃! k : Fin families5.length, ∃ e : Equiv.Perm (Fin 5), F = (families5[k].toFinset).image (Finset.image e) :=
  (real_iff F).trans ((SymNets.classification_five F).trans
    ⟨unique_of corr5 (fun hi hj e he => SymNets.distinct_five hi hj e he) F, fun h => back_of corr5 F h.exists⟩)
example : families5.length = 60 := rfl

end SymNets.Plain

#print axioms SymNets.Plain.classification3
#print axioms SymNets.Plain.classification4
#print axioms SymNets.Plain.classification5
