import SymNets.Data3
import SymNets.Data4
import SymNets.Data5

/-! # Classification of the families of stable supports for n = 3, 4, 5 -/
open Finset
namespace SymNets
variable {n : ℕ}

/-- a leaf of the search, from (class, permutation) or (number of classes, j) -/
def decode [NeZero n] (perms : List (Fin n → Fin n)) (cls : List (List ℕ)) (a : ℕ × ℕ) : ℕ :=
  if a.1 < cls.length then codeOf (perms.getD a.2 id) (cls.getD a.1 []) else codeR3 n (Fin.ofNat n a.2)

theorem leaves_ok [NeZero n] {perms : List (Fin n → Fin n)} {cls : List (List ℕ)}
    {pats : ℕ → List ℕ} {leaves : List (ℕ × ℕ)}
    (hperm : ∀ f ∈ perms, Function.Injective f)
    (h : go pats (2 ^ n - 1) 1 0 = leaves.map (decode perms cls)) :
    ∀ c ∈ go pats (2 ^ n - 1) 1 0,
      (∃ l ∈ cls, ∃ f : Fin n → Fin n, Function.Injective f ∧ c = codeOf f l) ∨
      ∃ j, c = codeR3 n j := by
  intro c hc
  rw [h] at hc
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hc
  unfold decode
  split_ifs with h1
  · refine Or.inl ⟨_, ?_, perms.getD a.2 id, ?_, rfl⟩
    · rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem h1
    · by_cases h2 : a.2 < perms.length
      · rw [List.getD_eq_getElem _ _ h2]; exact hperm _ (List.getElem_mem h2)
      · rw [List.getD_eq_default _ _ (not_lt.1 h2)]; exact Function.injective_id
  · exact Or.inr ⟨_, rfl⟩

/-- the family `F` is, up to a permutation of the neurons, one of the coded families of `cls` -/
def Listed (cls : List (List ℕ)) (F : Finset (Finset (Fin n))) : Prop :=
  ∃ l ∈ cls, ∃ e : Equiv.Perm (Fin n), F = (fam n l).image (Finset.image e)

theorem classify (cls : List (List ℕ))
    (up : ∀ W : Fin n → Fin n → ℝ, SymZero W →
      ∃ l ∈ cls, ∃ e : Equiv.Perm (Fin n), Realises W ((fam n l).image (Finset.image e)))
    (down : ∀ l ∈ cls, ∃ W : Fin n → Fin n → ℝ, SymZero W ∧ Realises W (fam n l))
    (F : Finset (Finset (Fin n))) :
    (∃ W : Fin n → Fin n → ℝ, SymZero W ∧ Realises W F) ↔ Listed cls F := by
  constructor
  · rintro ⟨W, hW, hF⟩
    obtain ⟨l, hl, e, he⟩ := up W hW
    exact ⟨l, hl, e, Finset.ext fun σ => by rw [hF σ, he σ]⟩
  · rintro ⟨l, hl, e, rfl⟩
    obtain ⟨W, hW, h⟩ := down l hl
    exact ⟨_, hW.comp e.symm, h.image e⟩

theorem down_of {cls : List (List ℕ)} {nets : List ((ℤ × List (List ℤ)) × List Cert)}
    (hsup : ∀ σ : Finset (Fin n), ∃ m < 2 ^ n, sup n m = σ)
    (h : ∀ k < cls.length, Good n (net (nets.getD k ((1, []), [])).1.1 (nets.getD k ((1, []), [])).1.2)
      (cls.getD k []) (nets.getD k ((1, []), [])).2) :
    ∀ l ∈ cls, ∃ W : Fin n → Fin n → ℝ, SymZero W ∧ Realises W (fam n l) := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
  have := (h k hk).realises hsup
  rw [List.getD_eq_getElem _ _ hk] at this
  exact ⟨_, this⟩

theorem act_lt (f : Fin n → Fin n) (m : ℕ) : act f m < 2 ^ n := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  rw [Bool.eq_false_iff]
  intro h
  rw [act, testBit_orAll] at h
  obtain ⟨a, _, rfl⟩ := h
  exact absurd (f a).2 (not_lt.2 hi)

/-- two listed classes related by a permutation are the same class -/
theorem distinct_of {cls : List (List ℕ)} {perms : List (Fin n → Fin n)}
    (hinj : ∀ a < 2 ^ n, ∀ b < 2 ^ n, sup n a = sup n b → a = b)
    (hlt : ∀ l ∈ cls, ∀ m ∈ l, m < 2 ^ n)
    (hall : ∀ e : Equiv.Perm (Fin n), ∃ f ∈ perms, ∀ i, e i = f i)
    (h : ∀ i < cls.length, ∀ f ∈ perms, ∀ j < cls.length,
      codeOf f (cls.getD i []) = orAll id (cls.getD j []) → i = j)
    {i j : ℕ} (hi : i < cls.length) (hj : j < cls.length) (e : Equiv.Perm (Fin n))
    (he : fam n (cls.getD j []) = (fam n (cls.getD i [])).image (Finset.image e)) : i = j := by
  obtain ⟨f, hf, hef⟩ := hall e
  have hef : ⇑e = f := funext hef
  have mi : cls.getD i [] ∈ cls := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have mj : cls.getD j [] ∈ cls := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  refine h i hi f hf j hj (Nat.eq_of_testBit_eq fun b => ?_)
  rw [Bool.eq_iff_iff, codeOf, testBit_orAll, testBit_orAll]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have : sup n (act f m) ∈ fam n (cls.getD j []) := by
      rw [he, hef, sup_act]; exact Finset.mem_image_of_mem _ (mem_fam.2 ⟨m, hm, rfl⟩)
    obtain ⟨a, ha, h'⟩ := mem_fam.1 this
    exact ⟨a, ha, hinj _ (hlt _ mj a ha) _ (act_lt f m) h'⟩
  · rintro ⟨a, ha, rfl⟩
    have : sup n a ∈ (fam n (cls.getD i [])).image (Finset.image e) := he ▸ mem_fam.2 ⟨a, ha, rfl⟩
    obtain ⟨τ, ht, h'⟩ := Finset.mem_image.1 this
    obtain ⟨m, hm, rfl⟩ := mem_fam.1 ht
    rw [hef, ← sup_act] at h'
    exact ⟨m, hm, hinj _ (act_lt f m) _ (hlt _ mj a ha) h'⟩

/-! ### n = 3 and n = 4 -/

theorem pats_of {pats : List (List ℕ)} {rs : List ℕ} (h1 : ∀ l ∈ pats, ∀ p ∈ l, p ∈ rs)
    (h2 : ∀ c ∈ rs, Forb n c) : ∀ m, ∀ p ∈ pats.getD m [], Forb n p := by
  intro m p hp
  by_cases h : m < pats.length
  · rw [List.getD_eq_getElem _ _ h] at hp
    exact h2 p (h1 _ (List.getElem_mem h) p hp)
  · rw [List.getD_eq_default _ _ (not_lt.1 h)] at hp; simp at hp

theorem reasons_forb {rs : List (Pat n)} (h : ∀ r ∈ rs, r.Ok) : ∀ c ∈ rs.map Pat.code, Forb n c := by
  intro c hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
  exact (h r hr).forb

theorem reasons5_forb {rs : List Pat5} (h : ∀ r ∈ rs, r.Ok) : ∀ c ∈ rs.map Pat5.code, Forb 5 c := by
  intro c hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
  exact (h r hr).forb

theorem sup_surj3 : ∀ σ : Finset (Fin 3), ∃ m < 2 ^ 3, sup 3 m = σ := by decide +kernel
theorem sup_surj4 : ∀ σ : Finset (Fin 4), ∃ m < 2 ^ 4, sup 4 m = σ := by decide +kernel
theorem sup_surj5 : ∀ σ : Finset (Fin 5), ∃ m < 2 ^ 5, sup 5 m = σ := by decide +kernel

/-- **n = 3.** -/
theorem classification_three (F : Finset (Finset (Fin 3))) :
    (∃ W : Fin 3 → Fin 3 → ℝ, SymZero W ∧ Realises W F) ↔ Listed D3.cls F :=
  classify _ (fun _ hW => search_sound (fun m => D3.pats.getD m []) _
      (pats_of (rs := D3.reasons.map Pat.code) (by decide +kernel) (reasons_forb (by decide +kernel)))
      sup_surj3 (leaves_ok (perms := D3.perms) (leaves := D3.leaves) (by decide +kernel)
        (by decide +kernel)) hW)
    (down_of (nets := D3.nets) sup_surj3 (by decide +kernel)) F

/-- **n = 4.** -/
theorem classification_four (F : Finset (Finset (Fin 4))) :
    (∃ W : Fin 4 → Fin 4 → ℝ, SymZero W ∧ Realises W F) ↔ Listed D4.cls F :=
  classify _ (fun _ hW => search_sound (fun m => D4.pats.getD m []) _
      (pats_of (rs := D4.reasons.map Pat.code) (by decide +kernel) (reasons_forb (by decide +kernel)))
      sup_surj4 (leaves_ok (perms := D4.perms) (leaves := D4.leaves) (by decide +kernel)
        (by decide +kernel)) hW)
    (down_of (nets := D4.nets) sup_surj4 (by decide +kernel)) F

theorem count_three : D3.cls.length = 7 := rfl
theorem count_four : D4.cls.length = 18 := rfl

theorem distinct_three {i j : ℕ} (hi : i < D3.cls.length) (hj : j < D3.cls.length)
    (e : Equiv.Perm (Fin 3)) (he : fam 3 (D3.cls.getD j []) = (fam 3 (D3.cls.getD i [])).image (Finset.image e)) :
    i = j :=
  distinct_of (perms := D3.perms) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hi hj e he

theorem distinct_four {i j : ℕ} (hi : i < D4.cls.length) (hj : j < D4.cls.length)
    (e : Equiv.Perm (Fin 4)) (he : fam 4 (D4.cls.getD j []) = (fam 4 (D4.cls.getD i [])).image (Finset.image e)) :
    i = j :=
  distinct_of (perms := D4.perms) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hi hj e he
end SymNets
