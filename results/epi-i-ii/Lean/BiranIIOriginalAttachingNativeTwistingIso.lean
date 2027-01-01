import BiranIINativeReesHomogeneousCoordinates
import BiranIIProjectiveLabelledHyperplaneMap
import EPIActualPositiveProjTwistingAdjoint

/-! The actual native Rees and actual τ-hyperplane graded maps pull
back the actual labelled plane O(n), n≥0, to their genuine O(n).
This applies the independently checked shared official Proj adjoint
theorem and does not duplicate descent. -/
namespace BiranII.OriginalAttachingNativeTwistingIso
open CategoryTheory AlgebraicGeometry reesAlgebra
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeReesHomogeneousCoordinates BiranII.ProjectiveLabelledHyperplaneMap
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k S : Type u} [CommRing k] [CommRing S]
variable (c : k →+* S) (J : Ideal S) (x : Option (Fin 2) → S)
variable (hx : ∀ a, x a ∈ J) (hJ : Ideal.span (Set.range x) = J)

local notation "F" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)

private theorem plane_axis_mem (a : Option (Fin 2)) :
    (MvPolynomial.X a : MvPolynomial (Option (Fin 2)) k) ∈ F 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k a)

private theorem plane_axis_cover :
    (⨆ a : Option (Fin 2), Proj.basicOpen F (MvPolynomial.X a)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top F (fun a : Option (Fin 2) => MvPolynomial.X a)
    (MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) k).le

abbrev originalNativeReesTwistingAdjoint (n : ℕ) :=
  Proj.actualPositiveTwistingArrow (nativeReesHomogeneousCoordinates (σ := Option (Fin 2)) c J x hx)
    (native_rees_homogeneous_coordinates_irrelevant c J x hx hJ) n

abbrev originalLabelledAttachingTwistingAdjoint (n : ℕ) :=
  Proj.actualPositiveTwistingArrow
    (projectiveLabelledHyperplaneGraded (k := k) (none : Option (Fin 2)))
    (projective_labelled_hyperplane_irrelevant (k := k) (none : Option (Fin 2))) n

theorem actual_original_native_rees_twisting_adjoint_isIso (n : ℕ) :
    IsIso (originalNativeReesTwistingAdjoint c J x hx hJ n) :=
  Proj.actual_positive_twisting_arrow_isIso_of_degree_one_cover
    (nativeReesHomogeneousCoordinates c J x hx)
    (native_rees_homogeneous_coordinates_irrelevant c J x hx hJ)
    n (fun a : Option (Fin 2) => MvPolynomial.X a) (plane_axis_mem (k := k))
    (plane_axis_cover (k := k))

theorem actual_original_labelled_attaching_twisting_adjoint_isIso (n : ℕ) :
    IsIso (originalLabelledAttachingTwistingAdjoint (k := k) n) :=
  Proj.actual_positive_twisting_arrow_isIso_of_degree_one_cover
    (projectiveLabelledHyperplaneGraded (k := k) (none : Option (Fin 2)))
    (projective_labelled_hyperplane_irrelevant (k := k) (none : Option (Fin 2)))
    n (fun a : Option (Fin 2) => MvPolynomial.X a) (plane_axis_mem (k := k))
    (plane_axis_cover (k := k))

def originalNativeReesTwistingIso (n : ℕ) := by
  have := actual_original_native_rees_twisting_adjoint_isIso c J x hx hJ n
  exact asIso (originalNativeReesTwistingAdjoint c J x hx hJ n)

def originalLabelledAttachingTwistingIso (n : ℕ) := by
  have := actual_original_labelled_attaching_twisting_adjoint_isIso (k := k) n
  exact asIso (originalLabelledAttachingTwistingAdjoint (k := k) n)

end
end BiranII.OriginalAttachingNativeTwistingIso
