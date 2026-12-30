import SymNets.Final
/-! n = 5: the search ends only on listed families -/
namespace SymNets
theorem perms5_inj : ∀ f ∈ D5.perms, Function.Injective f := by
  have h : (D5.perms.all fun f => decide (Function.Injective f)) = true := by decide +kernel
  exact fun f hf => of_decide_eq_true (List.all_eq_true.1 h f hf)

theorem search5_beq : (go (fun m => D5.pats.getD m []) (2 ^ 5 - 1) 1 0 == D5.codes) = true := by
  decide +kernel

theorem search5_codes : go (fun m => D5.pats.getD m []) (2 ^ 5 - 1) 1 0 = D5.codes :=
  eq_of_beq search5_beq
end SymNets
