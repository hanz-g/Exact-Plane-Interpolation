import EPIPaperICriticalOriginalRelativeMarkedHassePower
import Mathlib.Data.Fintype.EquivFin

/-! The integral Hasse coefficients at one original marked arc, through
total order strictly less than its weight. The polynomial lifting any
list is made by inverse translation of its finite monomial sum. -/
namespace EPIPaperI.CriticalOriginalRelativeMarkedHasseTruncation
open MvPolynomial EPIOneMarkedRees
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalMarkedPolynomialForwardLift
open EPIPaperI.CriticalOriginalRelativeMarkedHassePower

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev MarkedHasseIndex (n : ℕ) := {d : Fin 2 →₀ ℕ // d 0 + d 1 < n}

instance markedHasseIndexFinite (n : ℕ) : Finite (MarkedHasseIndex n) := by
  let e : MarkedHasseIndex n → Fin n × Fin n := fun d =>
    (⟨d.val 0, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) d.property⟩,
      ⟨d.val 1, Nat.lt_of_le_of_lt (Nat.le_add_left _ _) d.property⟩)
  apply Finite.of_injective e
  intro a b h
  have h0 := congrArg (fun x : Fin n × Fin n => x.1.val) h
  have h1 := congrArg (fun x : Fin n × Fin n => x.2.val) h
  apply Subtype.ext
  apply Finsupp.ext
  intro j
  fin_cases j
  · exact h0
  · exact h1

def actualMarkedShiftAlg (p : Marks k) (i : Fin 10) : Plane k →ₐ[Base k] Plane k :=
  MvPolynomial.aeval (fun a : Fin 2 => X a + C (markCoordinate (p i) a))

theorem actualMarkedShiftAlg_apply (p : Marks k) (i : Fin 10) (F : Plane k) :
    actualMarkedShiftAlg p i F = shiftToMarkedOrigin (markCoordinate (p i)) F := rfl

def actualMarkedHasseTruncation (p : Marks k) (i : Fin 10) (n : ℕ) :
    Plane k →ₗ[Base k] (MarkedHasseIndex n → Base k) :=
  LinearMap.pi (fun d => (MvPolynomial.lcoeff (Base k) d.val).comp
    (actualMarkedShiftAlg p i).toLinearMap)

theorem actualMarkedHasseTruncation_apply (p : Marks k) (i : Fin 10) (n : ℕ)
    (F : Plane k) (d : MarkedHasseIndex n) :
    actualMarkedHasseTruncation p i n F d =
      (shiftToMarkedOrigin (markCoordinate (p i)) F).coeff d.val := rfl

theorem actualMarkedHasseTruncation_eq_zero_iff (p : Marks k) (i : Fin 10) (n : ℕ)
    (F : Plane k) :
    actualMarkedHasseTruncation p i n F = 0 ↔ F ∈ (mark p i) ^ n := by
  rw [original_mark_power_iff_same_shifted_hasse]
  constructor
  · intro h d hd
    exact congrFun h ⟨d, hd⟩
  · intro h
    funext d
    exact h d.val d.property

private theorem actualMarkedShiftAlg_rightInverse (p : Marks k) (i : Fin 10) :
    Function.RightInverse (eval₂Hom C (axis p i)) (actualMarkedShiftAlg p i) := by
  have h : (shiftToMarkedOrigin (markCoordinate (p i))).comp
      (eval₂Hom C (axis p i)) = RingHom.id (Plane k) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change shiftToMarkedOrigin (markCoordinate (p i)) (eval₂Hom C (axis p i) (C c)) = C c
      simp only [shiftToMarkedOrigin, eval₂Hom_C]
    · intro a
      change shiftToMarkedOrigin (markCoordinate (p i)) (eval₂Hom C (axis p i) (X a)) = X a
      rw [eval₂Hom_X', axis, map_sub]
      simp only [shiftToMarkedOrigin, eval₂Hom_X', eval₂Hom_C, add_sub_cancel_right]
  intro F
  exact DFunLike.congr_fun h F

theorem actualMarkedHasseTruncation_surjective (p : Marks k) (i : Fin 10) (n : ℕ) :
    Function.Surjective (actualMarkedHasseTruncation p i n) := by
  classical
  let _ : Fintype (MarkedHasseIndex n) := Fintype.ofFinite _
  intro c
  let P : Plane k := ∑ d : MarkedHasseIndex n, monomial d.val (c d)
  refine ⟨eval₂Hom C (axis p i) P, ?_⟩
  funext d
  change (actualMarkedShiftAlg p i (eval₂Hom C (axis p i) P)).coeff d.val = c d
  rw [actualMarkedShiftAlg_rightInverse p i P]
  change (∑ t : MarkedHasseIndex n, monomial t.val (c t) : Plane k).coeff d.val = c d
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single d]
  · simp
  · intro e _ hne
    have hv : e.val ≠ d.val := fun h => hne (Subtype.ext h)
    simp only [MvPolynomial.coeff_monomial, ite_eq_right hv]
  · intro hd
    exact (hd (Finset.mem_univ d)).elim

end
end EPIPaperI.CriticalOriginalRelativeMarkedHasseTruncation
