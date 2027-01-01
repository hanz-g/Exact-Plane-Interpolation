import BiranIINativeRetainedBinaryProjectiveAutomorphism
import BiranIINativeFixedOldAttachingLayerMap
import EPIActualPositiveProjTwistingAdjoint

/-! The true actual automorphism of the original retained attaching
P¹ carries the actual O(d) pullback isomorphism. Its induced action on
the native homogeneous global sections is exactly substitution by
the same binary linear map, hence the already used binaryMotion is
the genuine geometric gluing action (with no arbitrary sheaf scalar). -/
namespace BiranII.NativeRetainedProjectiveTwistAction
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII MvPolynomial BiranII.ActualTauFirstAttachingTopForm
open BiranII.NativeRetainedBinaryFormEquiv
open BiranII.NativeAttachingBinaryProjectiveFractions
open BiranII.NativeAttachingBinaryProjectiveGroundSections
open BiranII.NativeIsoGroundGlobalSections
open BiranII.NativeRetainedBinaryProjectiveAutomorphism
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k] [Infinite k]
local notation "G" => (MvPolynomial.homogeneousSubmodule RetainedLabels k)
local notation "T" d:arg => (Proj.twistingSheaf G (d : ℤ))

theorem retainedProjectiveIrrelevant (g : (k × k) ≃ₗ[k] (k × k)) :
    HomogeneousIdeal.irrelevant G ≤
      (HomogeneousIdeal.irrelevant G).map (retainedLinearSubstitutionGraded k g.toLinearMap) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _ (by
    have h : Function.RightInverse
        (retainedLinearSubstitutionGraded k g.symm.toLinearMap)
        (retainedLinearSubstitutionGraded k g.toLinearMap) :=
      actual_retained_linear_substitution_leftInverse k g.symm
    exact h.surjective)

abbrev actualRetainedProjectiveTwistArrow (g : (k × k) ≃ₗ[k] (k × k)) (d : ℕ) :
    (Scheme.Modules.pullback (actualRetainedProjectiveLinearIso k g).hom).obj (T d) ⟶ T d :=
  Proj.actualPositiveTwistingArrow (retainedLinearSubstitutionGraded k g.toLinearMap)
    (retainedProjectiveIrrelevant k g) d

theorem actual_retained_projective_twist_arrow_isIso
    (g : (k × k) ≃ₗ[k] (k × k)) (d : ℕ) :
    IsIso (actualRetainedProjectiveTwistArrow k g d) := by
  let xs : RetainedLabels → MvPolynomial RetainedLabels k := X
  have hx (a : RetainedLabels) : xs a ∈ G 1 := MvPolynomial.X_mem_homogeneousSubmodule a
  have hCov : (⨆ a,Proj.basicOpen G (xs a)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G xs (MvPolynomial.irrelevant_eq_span_X RetainedLabels k).le
  exact Proj.actual_positive_twisting_arrow_isIso_of_degree_one_cover
    (retainedLinearSubstitutionGraded k g.toLinearMap) (retainedProjectiveIrrelevant k g)
    d xs hx hCov

def actualRetainedProjectiveTwistIso (g : (k × k) ≃ₗ[k] (k × k)) (d : ℕ) :
    (Scheme.Modules.pullback (actualRetainedProjectiveLinearIso k g).hom).obj (T d) ≅ T d :=
  let _ : IsIso (actualRetainedProjectiveTwistArrow k g d) :=
    actual_retained_projective_twist_arrow_isIso k g d
  asIso (actualRetainedProjectiveTwistArrow k g d)

def actualRetainedProjectiveGroundTwistAction (g : (k × k) ≃ₗ[k] (k × k)) (d : ℕ) :
    let _ : (Proj G).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) G⟩
    Γ(T d,⊤) ≃ₗ[k] Γ(T d,⊤) := by
  intro overP
  let _ : (Proj G).Over (Spec (CommRingCat.of k)) := overP
  let φ := actualRetainedProjectiveLinearIso k g
  let _ : φ.hom.IsOver (Spec (CommRingCat.of k)) :=
    ⟨actual_retained_projective_linear_iso_ground k g⟩
  exact (nativeActualIsoPullbackGroundSections k φ (T d)).trans
    (nativeActualModuleIsoGroundSections k (actualRetainedProjectiveTwistIso k g d))

theorem actual_retained_projective_twist_action_homogeneous
    (g : (k × k) ≃ₗ[k] (k × k)) (d : ℕ) (F : G d) :
    let _ : (Proj G).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) G⟩
    actualRetainedProjectiveGroundTwistAction k g d (actualNativeAttachingHomogeneousGroundSections k d F) =
      actualNativeAttachingHomogeneousGroundSections k d
        ⟨retainedLinearSubstitutionGraded k g.toLinearMap F.val,
          (retainedLinearSubstitutionGraded k g.toLinearMap).map_mem F.property⟩ := by
  intro overP
  let _ : (Proj G).Over (Spec (CommRingCat.of k)) := overP
  let f := retainedLinearSubstitutionGraded k g.toLinearMap
  let hf := retainedProjectiveIrrelevant k g
  let φ := actualRetainedProjectiveLinearIso k g
  let arrow := actualRetainedProjectiveTwistArrow k g d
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

def actualRetainedProjectiveBinaryAction (g : (k × k) ≃ₗ[k] (k × k)) (d : ℕ) :
    Layer k d ≃ₗ[k] Layer k d :=
  let _ : (Proj G).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) G⟩
  let E := (nativeRetainedBinaryFormEquiv k d).trans (actualNativeAttachingHomogeneousGroundSections k d)
  E.trans ((actualRetainedProjectiveGroundTwistAction k g d).trans E.symm)

theorem actual_retained_projective_binary_action_value
    (g : (k × k) ≃ₗ[k] (k × k)) (d : ℕ) (c : Layer k d) (z : k × k) :
    homValue (actualRetainedProjectiveBinaryAction k g d c) z = homValue c (g z) := by
  let _ : (Proj G).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) G⟩
  let F := nativeRetainedBinaryFormEquiv k d
  let H := actualNativeAttachingHomogeneousGroundSections k d
  let A := actualRetainedProjectiveGroundTwistAction k g d
  let x := F c
  let f := retainedLinearSubstitutionGraded k g.toLinearMap
  let y : G d := ⟨f x.val,f.map_mem x.property⟩
  have hAct : A (H x) = H y := actual_retained_projective_twist_action_homogeneous k g d x
  have hF : F (actualRetainedProjectiveBinaryAction k g d c) = y := by
    change F (F.symm (H.symm (A (H x)))) = y
    rw [hAct,H.symm_apply_apply,F.apply_symm_apply]
  calc
    _ = MvPolynomial.eval (retainedBinaryEvaluation k z)
        (F (actualRetainedProjectiveBinaryAction k g d c)).val :=
      (actual_retained_binary_form_value k d _ z).symm
    _ = MvPolynomial.eval (retainedBinaryEvaluation k z) y.val := by rw [hF]
    _ = MvPolynomial.eval (retainedBinaryEvaluation k (g z)) x.val :=
      actual_retained_linear_substitution_eval k g.toLinearMap x.val z
    _ = _ := actual_retained_binary_form_value k d c (g z)

theorem actual_original_binaryMotion_is_projective_twist_action
    (d : ℕ) (a b t : k) (ht : t ≠ 0) :
    actualRetainedProjectiveBinaryAction k (pointMotion a b t ht) d =
      binaryMotion (d+1) a b t ht := by
  apply LinearEquiv.ext
  intro c
  apply sub_eq_zero.mp
  apply (hom_zero_iff _).mpr
  intro z
  change valueMap k d z
      (actualRetainedProjectiveBinaryAction k (pointMotion a b t ht) d c -
        binaryMotion (d+1) a b t ht c) = 0
  rw [map_sub,sub_eq_zero]
  exact (actual_retained_projective_binary_action_value k _ d c z).trans
    ((point_motion d a b t ht) c z).symm
end
end BiranII.NativeRetainedProjectiveTwistAction
