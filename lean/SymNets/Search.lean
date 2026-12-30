import SymNets.Relabel

/-! # A finite search: soundness

Subsets of `Fin n` are coded by the bits of `m < 2^n` (`sup n m`), families of subsets by the bits of
a natural number (bit `m` for the subset `sup n m`). -/
open Finset
namespace SymNets

def sup (n m : ℕ) : Finset (Fin n) := univ.filter fun i => m.testBit i

theorem mem_sup {n m : ℕ} {i : Fin n} : i ∈ sup n m ↔ m.testBit i = true := by simp [sup]

/-- `c` codes a set of supports that are never all stable -/
def Forb (n c : ℕ) : Prop := ∀ W : Fin n → Fin n → ℝ, SymZero W →
  (∀ i, c.testBit i = true → Stable W (sup n i)) → False

/-- depth first search over families, cut as soon as a forbidden pattern appears -/
def go (pats : ℕ → List ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, cur => [cur]
  | k + 1, m, cur => go pats k (m + 1) cur ++
      (if (pats m).all (fun p => (p &&& (cur ||| 2 ^ m)) != p) then go pats k (m + 1) (cur ||| 2 ^ m)
        else [])

theorem go_spec {pats : ℕ → List ℕ} {S : ℕ → Prop}
    (hp : ∀ m, ∀ p ∈ pats m, (∀ i, p.testBit i = true → S i) → False) :
    ∀ k m cur, (∀ i, cur.testBit i = true ↔ (1 ≤ i ∧ i < m ∧ S i)) → 1 ≤ m →
      ∃ c ∈ go pats k m cur, ∀ i, c.testBit i = true ↔ (1 ≤ i ∧ i < m + k ∧ S i) := by
  intro k
  induction k with
  | zero => intro m cur h _; exact ⟨cur, by simp [go], h⟩
  | succ k ih =>
    intro m cur h hm
    by_cases hs : S m
    · have h' : ∀ i, (cur ||| 2 ^ m).testBit i = true ↔ (1 ≤ i ∧ i < m + 1 ∧ S i) := by
        intro i
        rw [Nat.testBit_or, Bool.or_eq_true, h, Nat.testBit_two_pow, decide_eq_true_iff]
        constructor
        · rintro (⟨a, b, c⟩ | rfl)
          · exact ⟨a, by omega, c⟩
          · exact ⟨hm, by omega, hs⟩
        · rintro ⟨a, b, c⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 b with b | b
          · exact Or.inl ⟨a, b, c⟩
          · exact Or.inr b.symm
      obtain ⟨c, hc, h2⟩ := ih (m + 1) _ h' (by omega)
      have hall : (pats m).all (fun p => (p &&& (cur ||| 2 ^ m)) != p) = true := by
        rw [List.all_eq_true]
        intro p hpm
        rw [bne_iff_ne]
        intro e
        refine hp m p hpm fun i hi => ?_
        rw [← e, Nat.testBit_and, Bool.and_eq_true] at hi
        exact ((h' i).1 hi.2).2.2
      refine ⟨c, ?_, fun i => by rw [h2]; constructor <;> rintro ⟨a, b, d⟩ <;> exact ⟨a, by omega, d⟩⟩
      unfold go; rw [if_pos hall]; exact List.mem_append_right _ hc
    · obtain ⟨c, hc, h2⟩ := ih (m + 1) cur (fun i => by
        rw [h]; constructor
        · rintro ⟨a, b, d⟩; exact ⟨a, by omega, d⟩
        · rintro ⟨a, b, d⟩
          refine ⟨a, ?_, d⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 b with b | rfl
          · exact b
          · exact absurd d hs) (by omega)
      refine ⟨c, ?_, fun i => by rw [h2]; constructor <;> rintro ⟨a, b, d⟩ <;> exact ⟨a, by omega, d⟩⟩
      unfold go; exact List.mem_append_left _ hc

/-- union of the powers `2 ^ g a` -/
def orAll {α : Type*} (g : α → ℕ) (l : List α) : ℕ := l.foldr (fun a c => 2 ^ g a ||| c) 0

theorem testBit_orAll {α : Type*} (g : α → ℕ) (l : List α) (i : ℕ) :
    (orAll g l).testBit i = true ↔ ∃ a ∈ l, g a = i := by
  induction l with
  | nil => simp [orAll]
  | cons a l ih =>
    have : orAll g (a :: l) = 2 ^ g a ||| orAll g l := rfl
    rw [this, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_iff]
    simp

/-- image of a coded subset under `f` -/
def act {n : ℕ} (f : Fin n → Fin n) (m : ℕ) : ℕ :=
  orAll (fun i => (f i).val) ((List.finRange n).filter fun i => m.testBit i)

theorem sup_act {n : ℕ} (f : Fin n → Fin n) (m : ℕ) : sup n (act f m) = (sup n m).image f := by
  ext j
  rw [mem_sup, act, testBit_orAll]
  simp [mem_sup, Fin.ext_iff]

/-- family of subsets given by a list of codes -/
def fam (n : ℕ) (l : List ℕ) : Finset (Finset (Fin n)) := (l.map (sup n)).toFinset

theorem mem_fam {n : ℕ} {l : List ℕ} {σ : Finset (Fin n)} : σ ∈ fam n l ↔ ∃ m ∈ l, sup n m = σ := by
  simp [fam]

/-- code of the image of the family `l` under `f` -/
def codeOf {n : ℕ} (f : Fin n → Fin n) (l : List ℕ) : ℕ := orAll (act f) l

/-- code of the family of all singletons except `{j}` -/
def codeR3 (n : ℕ) (j : Fin n) : ℕ :=
  orAll (fun i : Fin n => 2 ^ i.val) ((List.finRange n).filter fun i => i ≠ j)

theorem sup_two_pow {n : ℕ} (i : Fin n) : sup n (2 ^ i.val) = {i} := by
  ext j; rw [mem_sup, Nat.testBit_two_pow]; simp [Fin.ext_iff, eq_comm]

/-- Every network realises a family on the list, up to a permutation, provided that the search ends
on such families or on "all singletons except one". -/
theorem search_sound {n : ℕ} (pats : ℕ → List ℕ) (cls : List (List ℕ))
    (hp : ∀ m, ∀ p ∈ pats m, Forb n p)
    (hsup : ∀ σ : Finset (Fin n), ∃ m < 2 ^ n, sup n m = σ)
    (hgo : ∀ c ∈ go pats (2 ^ n - 1) 1 0,
      (∃ l ∈ cls, ∃ f : Fin n → Fin n, Function.Injective f ∧ c = codeOf f l) ∨
      ∃ j, c = codeR3 n j)
    {W : Fin n → Fin n → ℝ} (hW : SymZero W) :
    ∃ l ∈ cls, ∃ e : Equiv.Perm (Fin n), Realises W ((fam n l).image (Finset.image e)) := by
  have h2n : 0 < 2 ^ n := Nat.two_pow_pos n
  obtain ⟨c, hc, hb⟩ := go_spec (pats := pats) (S := fun i => Stable W (sup n i))
    (fun m p hpm h => hp m p hpm W hW h) (2 ^ n - 1) 1 0 (fun i => by
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]; omega) le_rfl
  have hb' : ∀ i, c.testBit i = true ↔ (1 ≤ i ∧ i < 2 ^ n ∧ Stable W (sup n i)) := by
    intro i; rw [hb, Nat.add_sub_cancel' h2n]
  have hst : ∀ σ, Stable W σ → ∃ m, c.testBit m = true ∧ sup n m = σ := by
    intro σ hσ
    obtain ⟨m, hm, rfl⟩ := hsup σ
    refine ⟨m, (hb' m).2 ⟨?_, hm, hσ⟩, rfl⟩
    by_contra h0
    have h0 : m = 0 := by omega
    obtain ⟨i, hi⟩ := hσ.1
    rw [mem_sup, h0] at hi; simp at hi
  rcases hgo c hc with ⟨l, hl, f, hf, e⟩ | ⟨j, e⟩
  · refine ⟨l, hl, Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun σ => ?_⟩
    have he : ⇑(Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)) = f := rfl
    rw [he, Finset.mem_image]
    constructor
    · rintro ⟨τ, ht, rfl⟩
      obtain ⟨m, hm, rfl⟩ := mem_fam.1 ht
      rw [← sup_act]
      refine ((hb' (act f m)).1 ?_).2.2
      rw [e, codeOf, testBit_orAll]; exact ⟨m, hm, rfl⟩
    · intro hσ
      obtain ⟨m, hm, rfl⟩ := hst σ hσ
      rw [e, codeOf, testBit_orAll] at hm
      obtain ⟨a, ha, rfl⟩ := hm
      exact ⟨sup n a, mem_fam.2 ⟨a, ha, rfl⟩, (sup_act f a).symm⟩
  · exfalso
    have hs : Stable W {j} := rule3 hW j fun i hi => by
      rw [← sup_two_pow i]
      refine ((hb' _).1 ?_).2.2
      rw [e, codeR3, testBit_orAll]; exact ⟨i, by simp [hi], rfl⟩
    obtain ⟨m, hm, h⟩ := hst _ hs
    rw [e, codeR3, testBit_orAll] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    rw [sup_two_pow, Finset.singleton_inj] at h
    simp at hi; exact hi h

/-! ### patterns -/

/-- a forbidden pattern with its reason, for every `n` -/
inductive Pat (n : ℕ)
  | sub (a b : ℕ)
  | r1 (a b t : ℕ) (i j k : Fin n)
  | r2i (p q r : ℕ) (a b c : Fin n)
  | r2ii (p q r : ℕ) (a b c : Fin n)

namespace Pat
variable {n : ℕ}
def code : Pat n → ℕ
  | sub a b => orAll id [a, b]
  | r1 a b t _ _ _ => orAll id [a, b, t]
  | r2i p q r _ _ _ => orAll id [p, q, r]
  | r2ii p q r _ _ _ => orAll id [p, q, r]

def Ok : Pat n → Prop
  | sub a b => sup n a ⊂ sup n b
  | r1 a b t i j k => i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ sup n a = {i, k} ∧ sup n b = {j, k} ∧
      i ∈ sup n t ∧ j ∈ sup n t
  | r2i p q r a b c => (a ∈ sup n p ∧ a ∈ sup n q ∧ a ∉ sup n r ∧ b ∈ sup n p ∧ b ∈ sup n r ∧
      b ∉ sup n q ∧ c ∈ sup n q ∧ c ∈ sup n r ∧ c ∉ sup n p) ∧
      (∀ i, i ≠ a → i ≠ b → i ≠ c → (i ∈ sup n p ↔ i ∈ sup n r)) ∧
      (∀ i, i ≠ a → i ≠ b → i ≠ c → (i ∈ sup n q ↔ i ∈ sup n r))
  | r2ii p q r a b c => (a ∈ sup n p ∧ a ∈ sup n q ∧ a ∉ sup n r ∧ b ∈ sup n p ∧ b ∈ sup n r ∧
      b ∉ sup n q ∧ c ∈ sup n q ∧ c ∉ sup n p) ∧
      (∀ i, i ≠ a → i ≠ b → (i ∈ sup n q ↔ i ∈ sup n r)) ∧
      (∀ i, i ≠ a → i ≠ b → i ∈ sup n p → i ∈ sup n q) ∧
      (∀ i j, i ∈ sup n p → j ∈ sup n p → i ≠ a → i ≠ b → j ≠ a → j ≠ b → i = j)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
instance : DecidablePred (Ok (n := n)) := fun p => by cases p <;> dsimp only [Ok] <;> infer_instance

theorem Ok.forb {p : Pat n} (h : p.Ok) : Forb n p.code := by
  intro W hW hs
  cases p <;> simp only [code, testBit_orAll, id] at hs
  · exact antichain hW (hs _ ⟨_, by simp, rfl⟩) (hs _ ⟨_, by simp, rfl⟩) h
  · exact pat1 hW _ _ _ h (hs _ ⟨_, by simp, rfl⟩) (hs _ ⟨_, by simp, rfl⟩) (hs _ ⟨_, by simp, rfl⟩)
  · exact pat2i hW _ _ _ h (hs _ ⟨_, by simp, rfl⟩) (hs _ ⟨_, by simp, rfl⟩) (hs _ ⟨_, by simp, rfl⟩)
  · exact pat2ii hW _ _ _ h (hs _ ⟨_, by simp, rfl⟩) (hs _ ⟨_, by simp, rfl⟩) (hs _ ⟨_, by simp, rfl⟩)
end Pat

/-- the patterns special to five neurons ; `k` tells which one -/
inductive Pat5
  | r2iii (p q r : ℕ) (f : Fin 5 → Fin 5)
  | r4 (p q r s : ℕ) (f : Fin 5 → Fin 5)
  | r5 (p q r s : ℕ) (f : Fin 5 → Fin 5)
  | r6 (p q r s : ℕ) (f : Fin 5 → Fin 5)
  | r7 (p q r s : ℕ) (f : Fin 5 → Fin 5)

namespace Pat5
def code : Pat5 → ℕ
  | r2iii p q r _ => orAll id [p, q, r]
  | r4 p q r s _ => orAll id [p, q, r, s]
  | r5 p q r s _ => orAll id [p, q, r, s]
  | r6 p q r s _ => orAll id [p, q, r, s]
  | r7 p q r s _ => orAll id [p, q, r, s]

def Ok : Pat5 → Prop
  | r2iii p q r f => Function.Injective f ∧ sup 5 p = image f {0, 1, 2} ∧
      sup 5 q = image f {0, 3, 4} ∧ sup 5 r = image f {1, 2, 3, 4}
  | r4 p q r s f => Function.Injective f ∧ sup 5 p = image f {0, 1} ∧ sup 5 q = image f {0, 2, 3} ∧
      sup 5 r = image f {0, 2, 4} ∧ sup 5 s = image f {1, 3, 4}
  | r5 p q r s f => Function.Injective f ∧ sup 5 p = image f {0, 1, 2} ∧
      sup 5 q = image f {0, 1, 3} ∧ sup 5 r = image f {0, 1, 4} ∧ sup 5 s = image f {2, 3, 4}
  | r6 p q r s f => Function.Injective f ∧ sup 5 p = image f {0, 1, 2} ∧
      sup 5 q = image f {0, 1, 3} ∧ sup 5 r = image f {0, 1, 4} ∧ sup 5 s = image f {0, 2, 3, 4}
  | r7 p q r s f => Function.Injective f ∧ sup 5 p = image f {0, 1} ∧ sup 5 q = image f {0, 2, 3} ∧
      sup 5 r = image f {0, 2, 4} ∧ sup 5 s = image f {1, 2, 3, 4}

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
instance : DecidablePred Ok := fun p => by cases p <;> dsimp only [Ok] <;> infer_instance

theorem Ok.forb {p : Pat5} (h : p.Ok) : Forb 5 p.code := by
  intro W hW hs
  cases p <;> simp only [code, testBit_orAll, id] at hs
  · exact pat2iii hW _ h (hs _ ⟨_, by simp, rfl⟩) (hs _ ⟨_, by simp, rfl⟩) (hs _ ⟨_, by simp, rfl⟩)
  · exact pat4 hW _ h (hs _ ⟨_, by simp, rfl⟩) (hs _ ⟨_, by simp, rfl⟩) (hs _ ⟨_, by simp, rfl⟩)
      (hs _ ⟨_, by simp, rfl⟩)
  · exact pat5 hW _ h (hs _ ⟨_, by simp, rfl⟩) (hs _ ⟨_, by simp, rfl⟩) (hs _ ⟨_, by simp, rfl⟩)
      (hs _ ⟨_, by simp, rfl⟩)
  · exact pat6 hW _ h (hs _ ⟨_, by simp, rfl⟩) (hs _ ⟨_, by simp, rfl⟩) (hs _ ⟨_, by simp, rfl⟩)
      (hs _ ⟨_, by simp, rfl⟩)
  · exact pat7 hW _ h (hs _ ⟨_, by simp, rfl⟩) (hs _ ⟨_, by simp, rfl⟩) (hs _ ⟨_, by simp, rfl⟩)
      (hs _ ⟨_, by simp, rfl⟩)
end Pat5
end SymNets
