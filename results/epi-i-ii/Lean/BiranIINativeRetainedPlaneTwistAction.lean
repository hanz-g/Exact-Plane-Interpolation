import BiranIINativeRetainedPlaneExtension
import EPIActualPositiveProjTwistingAdjoint

/-! The actual extension of the retained linear transformation to the
same labelled plane transports its actual positive twisting module.
The homogeneous section action is the exact adjoint of the actual
graded ring map; thus the line action has its specified normalization. -/
namespace BiranII.NativeRetainedPlaneTwistAction
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open MvPolynomial BiranII.NativeRetainedPlaneExtension
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k] [Infinite k]
local notation "G" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "T" d:arg => (Proj.twistingSheaf G (d : ℤ))

theorem retainedPlaneIrrelevant (g : (k × k) ≃ₗ[k] (k × k)) :
    HomogeneousIdeal.irrelevant G ≤
      (HomogeneousIdeal.irrelevant G).map (planeLinearSubstitutionGraded k g.toLinearMap) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _ (by
    have h : Function.RightInverse
        (planeLinearSubstitutionGraded k g.symm.toLinearMap)
        (planeLinearSubstitutionGraded k g.toLinearMap) :=
      actual_plane_linear_substitution_leftInverse k g.symm
    exact h.surjective)

abbrev actualRetainedPlaneTwistArrow (g : (k × k) ≃ₗ[k] (k × k)) (d : ℕ) :
    (Scheme.Modules.pullback (actualRetainedPlaneIso k g).hom).obj (T d) ⟶ T d :=
  Proj.actualPositiveTwistingArrow (planeLinearSubstitutionGraded k g.toLinearMap)
    (retainedPlaneIrrelevant k g) d

theorem actual_retained_plane_twist_arrow_isIso
    (g : (k × k) ≃ₗ[k] (k × k)) (d : ℕ) :
    IsIso (actualRetainedPlaneTwistArrow k g d) := by
  let xs : Option (Fin 2) → MvPolynomial (Option (Fin 2)) k := X
  have hx (a : Option (Fin 2)) : xs a ∈ G 1 := MvPolynomial.X_mem_homogeneousSubmodule a
  have hCov : (⨆ a, Proj.basicOpen G (xs a)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G xs (MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) k).le
  exact Proj.actual_positive_twisting_arrow_isIso_of_degree_one_cover
    (planeLinearSubstitutionGraded k g.toLinearMap) (retainedPlaneIrrelevant k g)
    d xs hx hCov

def actualRetainedPlaneTwistIso (g : (k × k) ≃ₗ[k] (k × k)) (d : ℕ) :
    (Scheme.Modules.pullback (actualRetainedPlaneIso k g).hom).obj (T d) ≅ T d :=
  let _ : IsIso (actualRetainedPlaneTwistArrow k g d) :=
    actual_retained_plane_twist_arrow_isIso k g d
  asIso (actualRetainedPlaneTwistArrow k g d)

theorem actual_retained_plane_twist_iso_homogeneous
    (g : (k × k) ≃ₗ[k] (k × k)) (d : ℕ) (F : G d) :
    (actualRetainedPlaneTwistIso k g d).hom.app ⊤
        (((pullbackPushforwardAdjunction (actualRetainedPlaneIso k g).hom).unit.app (T d)).app ⊤
          (Proj.toTwistingSheaf G (rfl : (d : ℤ) = d) ⊤ F)) =
      Proj.toTwistingSheaf G (rfl : (d : ℤ) = d) ⊤
        ⟨planeLinearSubstitutionGraded k g.toLinearMap F.val,
          (planeLinearSubstitutionGraded k g.toLinearMap).map_mem F.property⟩ := by
  let f := planeLinearSubstitutionGraded k g.toLinearMap
  let hf := retainedPlaneIrrelevant k g
  let φ := actualRetainedPlaneIso k g
  let arrow := actualRetainedPlaneTwistArrow k g d
  let s := Proj.toTwistingSheaf G (rfl : (d : ℤ) = d) ⊤ F
  have hAdj : (pullbackPushforwardAdjunction φ.hom).unit.app (T d) ≫
      (pushforward φ.hom).map arrow = Proj.twistingSheafMap f hf (d : ℤ) :=
    ((pullbackPushforwardAdjunction φ.hom).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  have hApp := congrArg (fun m : T d ⟶ (pushforward φ.hom).obj (T d) => m.app ⊤ s) hAdj
  rw [Scheme.Modules.Hom.comp_app,pushforward_map_app] at hApp
  change arrow.app ⊤ (((pullbackPushforwardAdjunction φ.hom).unit.app (T d)).app ⊤ s) =
    Proj.toTwistingSheaf G (rfl : (d : ℤ) = d) ⊤ ⟨f F.val,f.map_mem F.property⟩
  exact hApp.trans (Proj.twistingSheafMap_app_toTwistingSheaf f hf ⊤
    (rfl : (d : ℤ) = d) F)

end
end BiranII.NativeRetainedPlaneTwistAction
