import SymNets.Rules
import SymNets.Rule2ii
import SymNets.FiveB

/-! # Relabelling, and the rules in a form that a finite check can use -/
open Finset
namespace SymNets
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem SymZero.comp {C : ι → ι → ℝ} (h : SymZero C) (f : ι → ι) :
    SymZero (fun i j => C (f i) (f j)) := ⟨fun _ _ => h.symm _ _, fun _ => h.diag _⟩

/-- a stable support of the relabelled network -/
theorem Stable.comp {W : ι → ι → ℝ} (e : Equiv.Perm ι) {σ : Finset ι}
    (h : Stable W (σ.image e)) : Stable (fun i j => W (e i) (e j)) σ := by
  obtain ⟨hne, x, h1, h2, h3, h4, h5⟩ := h
  have mem : ∀ i, e i ∈ σ.image e ↔ i ∈ σ := fun i => by simp
  have hs : ∀ (i : ι) (v : ι → ℝ), ∑ j, W (e i) (e j) * v (e j) = ∑ j, W (e i) j * v j :=
    fun i v => Equiv.sum_comp e fun j => W (e i) j * v j
  refine ⟨Finset.image_nonempty.1 hne, fun i => x (e i), fun i hi => h1 _ ((mem i).2 hi),
    fun i hi => h2 _ (fun h => hi ((mem i).1 h)), fun i hi => ?_, fun k hk => ?_, fun v hv hne' => ?_⟩
  · rw [hs i x]; exact h3 _ ((mem i).2 hi)
  · rw [hs k x]; exact h4 _ (fun h => hk ((mem k).1 h))
  · have := h5 (fun i => v (e.symm i)) (fun i hi => hv _ (fun h => hi (by
      have := (mem _).2 h; rwa [e.apply_symm_apply] at this))) (fun h => hne' (by
        funext i; have := congrFun h (e i); simpa using this))
    rw [← Equiv.sum_comp e] at this
    simp only [Equiv.symm_apply_apply] at this
    convert this using 3 with i
    rw [← hs i (fun i => v (e.symm i))]; simp

theorem stable_image_iff (W : ι → ι → ℝ) (e : Equiv.Perm ι) (σ : Finset ι) :
    Stable W (σ.image e) ↔ Stable (fun i j => W (e i) (e j)) σ := by
  refine ⟨Stable.comp e, fun h => ?_⟩
  have h' : Stable (fun i j => W (e i) (e j)) ((σ.image e).image e.symm) := by
    rw [Finset.image_image]; simpa using h
  have := h'.comp e.symm
  simpa using this

/-- the network realises the family `F` : its stable supports are exactly the members of `F` -/
def Realises (W : ι → ι → ℝ) (F : Finset (Finset ι)) : Prop := ∀ σ, σ ∈ F ↔ Stable W σ

theorem Realises.image {W : ι → ι → ℝ} {F : Finset (Finset ι)} (h : Realises W F)
    (e : Equiv.Perm ι) :
    Realises (fun i j => W (e.symm i) (e.symm j)) (F.image (Finset.image e)) := by
  intro σ
  rw [← stable_image_iff W e.symm σ, ← h]
  constructor
  · intro hs
    obtain ⟨τ, ht, rfl⟩ := Finset.mem_image.1 hs
    rw [Finset.image_image]; simpa using ht
  · intro hs
    exact Finset.mem_image.2 ⟨_, hs, by rw [Finset.image_image]; simp⟩

/-- no stable support contains another one -/
theorem antichain {W : ι → ι → ℝ} (hW : SymZero W) {σ τ : Finset ι} (h1 : Stable W σ)
    (h2 : Stable W τ) (h : σ ⊂ τ) : False := by
  have hC := toC_symZero hW
  obtain ⟨p, l, hp⟩ := h1.ess hW
  obtain ⟨q, m, hq⟩ := h2.ess hW
  obtain ⟨k, hk, hk'⟩ := Finset.exists_of_ssubset h
  have hpz : ∀ i, i ∉ τ → p i = 0 := fun i hi => hp.zero i fun h' => hi (h.1 h')
  have a := hq.le hC hpz
  have b := hp.B_right hp.zero
  have c := hq.B_right hpz
  have d := hp.B_right_lt hq.nonneg hk' (hq.pos k hk)
  rw [hp.sum] at a b c; rw [hq.sum] at d
  rw [B_comm hC] at c
  linarith

/-! ### forbidden patterns with decidable side conditions -/
variable {W : ι → ι → ℝ}

theorem pat1 (hW : SymZero W) (i j k : ι) {A B T : Finset ι}
    (h : i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ A = {i, k} ∧ B = {j, k} ∧ i ∈ T ∧ j ∈ T)
    (h1 : Stable W A) (h2 : Stable W B) (h3 : Stable W T) : False := by
  obtain ⟨a, b, c, rfl, rfl, hi, hj⟩ := h
  obtain ⟨_, _, h1⟩ := h1.ess hW; obtain ⟨_, _, h2⟩ := h2.ess hW; obtain ⟨_, _, h3⟩ := h3.ess hW
  exact rule1 (toC_symZero hW) a b c h1 h2 h3 hi hj

theorem pat2i (hW : SymZero W) (a b c : ι) {P Q R : Finset ι}
    (h : (a ∈ P ∧ a ∈ Q ∧ a ∉ R ∧ b ∈ P ∧ b ∈ R ∧ b ∉ Q ∧ c ∈ Q ∧ c ∈ R ∧ c ∉ P) ∧
      (∀ i, i ≠ a → i ≠ b → i ≠ c → (i ∈ P ↔ i ∈ R)) ∧
      (∀ i, i ≠ a → i ≠ b → i ≠ c → (i ∈ Q ↔ i ∈ R)))
    (h1 : Stable W P) (h2 : Stable W Q) (h3 : Stable W R) : False := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, hP, hQ⟩ := h
  obtain ⟨_, _, h1⟩ := h1.ess hW; obtain ⟨_, _, h2⟩ := h2.ess hW; obtain ⟨_, _, h3⟩ := h3.ess hW
  exact rule2i (toC_symZero hW) h1 h2 h3 a1 a2 a3 a4 a5 a6 a7 a8 a9 hP hQ

theorem pat2ii (hW : SymZero W) (a b c : ι) {P Q R : Finset ι}
    (h : (a ∈ P ∧ a ∈ Q ∧ a ∉ R ∧ b ∈ P ∧ b ∈ R ∧ b ∉ Q ∧ c ∈ Q ∧ c ∉ P) ∧
      (∀ i, i ≠ a → i ≠ b → (i ∈ Q ↔ i ∈ R)) ∧ (∀ i, i ≠ a → i ≠ b → i ∈ P → i ∈ Q) ∧
      (∀ i j, i ∈ P → j ∈ P → i ≠ a → i ≠ b → j ≠ a → j ≠ b → i = j))
    (h1 : Stable W P) (h2 : Stable W Q) (h3 : Stable W R) : False := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, x, y, z⟩ := h
  obtain ⟨_, _, h1⟩ := h1.ess hW; obtain ⟨_, _, h2⟩ := h2.ess hW; obtain ⟨_, _, h3⟩ := h3.ess hW
  exact rule2ii (toC_symZero hW) h1 h2 h3 a1 a2 a3 a4 a5 a6 a7 a8 x y z

section five
variable {W : Fin 5 → Fin 5 → ℝ}

theorem Stable.ess_comp (hW : SymZero W) {f : Fin 5 → Fin 5} (hf : Function.Injective f)
    {σ : Finset (Fin 5)} (h : Stable W (σ.image f)) :
    ∃ p l, Ess (toC fun i j => W (f i) (f j)) σ p l :=
  Stable.ess (hW.comp f) (Stable.comp (Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)) h)

theorem pat2iii (hW : SymZero W) (f : Fin 5 → Fin 5) {P Q R : Finset (Fin 5)}
    (h : Function.Injective f ∧ P = image f {0, 1, 2} ∧ Q = image f {0, 3, 4} ∧
      R = image f {1, 2, 3, 4}) (h1 : Stable W P) (h2 : Stable W Q) (h3 : Stable W R) : False := by
  obtain ⟨hf, rfl, rfl, rfl⟩ := h
  obtain ⟨_, _, h1⟩ := h1.ess_comp hW hf; obtain ⟨_, _, h2⟩ := h2.ess_comp hW hf
  obtain ⟨_, _, h3⟩ := h3.ess_comp hW hf
  exact rule2iii (toC_symZero (hW.comp f)) h1 h2 h3

theorem pat4 (hW : SymZero W) (f : Fin 5 → Fin 5) {P Q R S : Finset (Fin 5)}
    (h : Function.Injective f ∧ P = image f {0, 1} ∧ Q = image f {0, 2, 3} ∧
      R = image f {0, 2, 4} ∧ S = image f {1, 3, 4})
    (h1 : Stable W P) (h2 : Stable W Q) (h3 : Stable W R) (h4 : Stable W S) : False := by
  obtain ⟨hf, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨_, _, h1⟩ := h1.ess_comp hW hf; obtain ⟨_, _, h2⟩ := h2.ess_comp hW hf
  obtain ⟨_, _, h3⟩ := h3.ess_comp hW hf; obtain ⟨_, _, h4⟩ := h4.ess_comp hW hf
  exact rule4 (toC_symZero (hW.comp f)) h1 h2 h3 h4

theorem pat5 (hW : SymZero W) (f : Fin 5 → Fin 5) {P Q R S : Finset (Fin 5)}
    (h : Function.Injective f ∧ P = image f {0, 1, 2} ∧ Q = image f {0, 1, 3} ∧
      R = image f {0, 1, 4} ∧ S = image f {2, 3, 4})
    (h1 : Stable W P) (h2 : Stable W Q) (h3 : Stable W R) (h4 : Stable W S) : False := by
  obtain ⟨hf, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨_, _, h1⟩ := h1.ess_comp hW hf; obtain ⟨_, _, h2⟩ := h2.ess_comp hW hf
  obtain ⟨_, _, h3⟩ := h3.ess_comp hW hf; obtain ⟨_, _, h4⟩ := h4.ess_comp hW hf
  exact rule5 (toC_symZero (hW.comp f)) h1 h2 h3 h4

theorem pat6 (hW : SymZero W) (f : Fin 5 → Fin 5) {P Q R S : Finset (Fin 5)}
    (h : Function.Injective f ∧ P = image f {0, 1, 2} ∧ Q = image f {0, 1, 3} ∧
      R = image f {0, 1, 4} ∧ S = image f {0, 2, 3, 4})
    (h1 : Stable W P) (h2 : Stable W Q) (h3 : Stable W R) (h4 : Stable W S) : False := by
  obtain ⟨hf, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨_, _, h1⟩ := h1.ess_comp hW hf; obtain ⟨_, _, h2⟩ := h2.ess_comp hW hf
  obtain ⟨_, _, h3⟩ := h3.ess_comp hW hf; obtain ⟨_, _, h4⟩ := h4.ess_comp hW hf
  exact rule6 (toC_symZero (hW.comp f)) h1 h2 h3 h4

theorem pat7 (hW : SymZero W) (f : Fin 5 → Fin 5) {P Q R S : Finset (Fin 5)}
    (h : Function.Injective f ∧ P = image f {0, 1} ∧ Q = image f {0, 2, 3} ∧
      R = image f {0, 2, 4} ∧ S = image f {1, 2, 3, 4})
    (h1 : Stable W P) (h2 : Stable W Q) (h3 : Stable W R) (h4 : Stable W S) : False := by
  obtain ⟨hf, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨_, _, h1⟩ := h1.ess_comp hW hf; obtain ⟨_, _, h2⟩ := h2.ess_comp hW hf
  obtain ⟨_, _, h3⟩ := h3.ess_comp hW hf; obtain ⟨_, _, h4⟩ := h4.ess_comp hW hf
  exact rule7 (toC_symZero (hW.comp f)) h1 h2 h3 h4

end five
end SymNets
