import SymNets.Final5g
/-! n = 5: the 60 listed families are pairwise inequivalent -/
namespace SymNets
theorem perms5_all : ∀ e : Equiv.Perm (Fin 5), ∃ f ∈ D5.perms, ∀ i, e i = f i := by decide +kernel
theorem clsCodes5 : ∀ j < 60, orAll id (D5.cls.getD j []) = D5.clsCodes.getD j 0 := by decide +kernel

theorem clsCodes5_inj : ∀ i < 60, ∀ j < 60, D5.clsCodes.getD i 0 = D5.clsCodes.getD j 0 → i = j := by
  decide +kernel
theorem codes5 (i : ℕ) (hi : i < D5.cls.length) (f) (hf : f ∈ D5.perms) (j : ℕ)
    (hj : j < D5.cls.length) (e : codeOf f (D5.cls.getD i []) = orAll id (D5.cls.getD j [])) :
    i = j := by
  have hi : i < 60 := hi
  have ha : Alone i := by
    have h : i = 10 * (i / 10) + i % 10 := (Nat.div_add_mod i 10).symm
    have h1 : i % 10 < 10 := Nat.mod_lt _ (by norm_num)
    have h2 : i / 10 < 6 := by omega
    rw [h]
    generalize i % 10 = r at h1
    generalize i / 10 = q at h2
    interval_cases q
    exacts [alone_0 r h1, alone_1 r h1, alone_2 r h1, alone_3 r h1, alone_4 r h1, alone_5 r h1]
  have hj' : j < D5.clsCodes.length := hj
  have := List.all_eq_true.1 (List.all_eq_true.1 ha f hf) (D5.clsCodes.getD j 0)
    (by rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj')
  rw [e, clsCodes5 j hj, Bool.or_eq_true] at this
  rcases this with h | h
  · exact (clsCodes5_inj j hj i hi (Nat.eq_of_beq_eq_true h)).symm
  · simp at h
end SymNets
