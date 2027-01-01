import BiranIIOriginalAttachingNativeTwistingIso

/-! Actual section-level readback of the very same named attaching
twisting iso already used by the original selected vertical trace.
The coordinate deleted is precisely the original parameter none. -/
namespace BiranII.OriginalAttachingTwistingFormReadback
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalAttachingNativeTwistingIso BiranII.ProjectiveLabelledHyperplaneMap
open BiranII.PolynomialDeletePivot
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

variable (k : Type u) [Field k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "GL" => (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)

theorem actual_original_attaching_twisting_form_readback (n : ℕ) (F : GP n) :
    let T := Proj.twistingSheaf GP (n : ℤ)
    let j := projectiveLabelledHyperplane (k := k) (none : Option (Fin 2))
    let f := projectiveLabelledHyperplaneGraded (k := k) (none : Option (Fin 2))
    (originalLabelledAttachingTwistingIso (k := k) n).hom.app ⊤
      (((pullbackPushforwardAdjunction j).unit.app T).app ⊤
        (Proj.toTwistingSheaf GP (rfl : (n : ℤ) = n) ⊤ F)) =
      Proj.toTwistingSheaf GL (rfl : (n : ℤ) = n) ⊤
        ⟨polynomialDeletePivot (k := k) (none : Option (Fin 2)) F.val,
          f.map_mem F.property⟩ := by
  intro T j f
  let T' := Proj.twistingSheaf GL (n : ℤ)
  let hf := projective_labelled_hyperplane_irrelevant (k := k) (none : Option (Fin 2))
  let A := pullbackPushforwardAdjunction j
  let g : T ⟶ (pushforward j).obj T' := Proj.twistingSheafMap f hf (n : ℤ)
  let e : (pullback j).obj T ≅ T' := originalLabelledAttachingTwistingIso (k := k) n
  have hEq : e.hom = (A.homEquiv T T').symm g := rfl
  have hm : A.unit.app T ≫ (pushforward j).map e.hom = g :=
    (A.homEquiv_unit T T' e.hom).symm.trans (by
      rw [hEq]
      exact (A.homEquiv T T').apply_symm_apply g)
  let sF := Proj.toTwistingSheaf GP (rfl : (n : ℤ) = n) ⊤ F
  have h := congrArg (fun q : T ⟶ (pushforward j).obj T' => q.app ⊤ sF) hm
  change e.hom.app ⊤ ((A.unit.app T).app ⊤ sF) = g.app ⊤ sF at h
  exact h.trans (Proj.twistingSheafMap_app_toTwistingSheaf f hf ⊤ (rfl : (n : ℤ) = n) F)

end
end BiranII.OriginalAttachingTwistingFormReadback
