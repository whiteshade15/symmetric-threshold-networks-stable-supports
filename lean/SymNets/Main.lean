import SymNets.Final5a
import SymNets.Final5b
import SymNets.Final5c
import SymNets.Final5d
import SymNets.Final5e

/-! # The case n = 5 -/
open Finset
namespace SymNets

/-- **n = 5.** -/
theorem classification_five (F : Finset (Finset (Fin 5))) :
    (∃ W : Fin 5 → Fin 5 → ℝ, SymZero W ∧ Realises W F) ↔ Listed D5.cls F :=
  classify _ (fun _ hW => search_sound (fun m => D5.pats.getD m []) _
      (pats_of pats5_mem (fun c hc => (List.mem_append.1 hc).elim
        (reasons_forb reasons5_ok.1 c) (reasons5_forb reasons5_ok.2 c)))
      sup_surj5 (leaves_ok perms5_inj (search5_codes.trans leaves5.symm)) hW)
    (down_of sup_surj5 nets5_good) F

theorem count_five : D5.cls.length = 60 := rfl

theorem distinct_five {i j : ℕ} (hi : i < D5.cls.length) (hj : j < D5.cls.length)
    (e : Equiv.Perm (Fin 5))
    (he : fam 5 (D5.cls.getD j []) = (fam 5 (D5.cls.getD i [])).image (Finset.image e)) : i = j :=
  distinct_of (by decide +kernel) (by decide +kernel) perms5_all codes5 hi hj e he

end SymNets

#print axioms SymNets.classification_three
#print axioms SymNets.classification_four
#print axioms SymNets.classification_five
#print axioms SymNets.distinct_three
#print axioms SymNets.distinct_four
#print axioms SymNets.distinct_five
