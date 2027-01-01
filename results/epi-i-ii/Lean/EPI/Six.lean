import EPI.MarkedMinor
import M6OriginalDet

/-!
Paper I for m = 6. The underlying map here is the original atSites, not a
determinant hypothesis. No identification with sections on a blow-up is used.
-/
namespace EPI.Six
open BiranII EPIShared.ActualAtSitesMatrix PaperOneDirectM6
noncomputable section
set_option autoImplicit false

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev orders : Fin 10 → ℕ := fun _ => 6

theorem length_eq : jetLength orders = 210 := by
  simp only [jetLength, orders, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  decide

theorem square : tri 20 = jetLength orders := by rw [length_eq]; decide

theorem critical20 : critical (jetLength orders) 20 := by
  rw [length_eq]
  exact ⟨by decide,by decide⟩

/-- The original integer marking reduced in the field with 17 elements. -/
theorem modular : planeExact orders (atIntegers (ZMod 17) z) 20 := by
  exact exact_of_integer_selection (K := ZMod 17) (n := orders) (d := 20) z rSel cSel (min_le_of_left_le (by decide))
    realA_det_ne_zero

theorem modular_bijective : Function.Bijective (atSites orders (atIntegers (ZMod 17) z) 20) :=
  bijective_of_square modular square

theorem modular_all (d : ℕ) : planeExact orders (atIntegers (ZMod 17) z) d :=
  (all_cutoffs_iff critical20).mpr ⟨modular,fun h => (square.not_lt h).elim⟩ d

theorem tests : CriticalPrime orders 20 :=
  ⟨primeTest_of_planeExact modular,fun h => (square.not_lt h).elim⟩

variable (K : Type*) [Field K] [CharZero K]

theorem at_original (d : ℕ) : planeExact orders (atIntegers K z) d :=
  planeExact_atIntegers_of_reduction K (modular_all d)

theorem original_bijective : Function.Bijective (atSites orders (atIntegers K z) 20) :=
  bijective_of_square (at_original K 20) square

theorem original_distinct : Function.Injective (atIntegers K z) := by
  intro i j h
  have e := congrArg Prod.fst h
  change ((i.val : ℤ) : K) = ((j.val : ℤ) : K) at e
  exact Fin.ext (by exact_mod_cast e)

theorem generic (D : ℕ) : genericExact K orders (D+1) :=
  generic_all_cutoffs critical20 tests _

/-- The dimension formula at every degree, and the square isomorphism, on
a single open in the affine ten-point configuration space. -/
theorem one_open : principalGood fun p : Fin 10 → K × K =>
    Function.Injective p ∧ (∀ D, planeDim orders p (D+1) = tri (D+1) - 210) ∧
      Function.Bijective (atSites orders p 20) := by
  obtain ⟨P,hP,he⟩ := critical_principal (K := K) critical20 tests
  refine ⟨P,hP,fun p hp => ⟨(he p hp).1,fun D => ?_,
    bijective_of_square ((he p hp).2 20) square⟩⟩
  rw [← length_eq]
  exact (he p hp).2 (D+1)

/-- Paper II, the zero remainder case. A single outer order 20 test
suffices to replace that mark by ten order-6 marks. -/
theorem replace_twenty {α : Type*} [Fintype α] (m : α → ℕ) (D : ℕ)
    (h : genericExact K (Sum.elim m (fun _ : Unit => 20)) (D+1)) :
    genericExact K (Sum.elim m orders) (D+1) :=
  generic_replacement m orders D critical20 (generic K 19) (generic K 20) h
    (fun lt => (square.not_lt lt).elim)

end
end EPI.Six
