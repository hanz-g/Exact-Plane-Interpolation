import BiranIINativeAttachingBinaryProjectiveGroundSections
import BiranIISecondGraphNativeStructureSections

/-! Constants on the actual retained P¹. The ground map is the real
Proj-to-Spec structural map; every original native structure section
comes from the same field k. Use the exact natural O(0) comparison. -/
namespace BiranII.NativeAttachingStructureConstants
open AlgebraicGeometry CategoryTheory
open BiranII.NativeAttachingBinaryProjectiveFractions BiranII.NativeAttachingBinaryProjectiveGroundSections
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "G" => (attachingGrading k)

private theorem actual_attaching_grade_zero_surjective :
    Function.Surjective (algebraMap k (G 0)) := by
  intro x
  have hmem : x.val ∈ (1 : Submodule k (MvPolynomial AttachingLabels k)) :=
    (MvPolynomial.homogeneousSubmodule_zero (σ := AttachingLabels) (R := k)) ▸ x.property
  obtain ⟨r,hr⟩ := Submodule.mem_one.mp hmem
  exact ⟨r,Subtype.ext ((SetLike.GradeZero.coe_algebraMap G r).trans hr)⟩

theorem actual_native_attaching_structure_constant_readback (c : k) :
    (Proj.sectionsLinearEquivTwistingSheafZero G ⊤)
      ((Proj.toSpecCoeff (R := k) G).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) =
      Proj.toTwistingSheaf G (rfl : (0 : ℤ) = 0) ⊤ (algebraMap k (G 0) c) := by
  let s := (Proj.toSpecCoeff (R := k) G).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)
  let F := algebraMap k (G 0) c
  apply Proj.twistingSheaf.ext
  intro x
  change ((Proj.sectionsLinearEquivTwistingSheafZero G ⊤) s).val x =
    (Proj.toTwistingSheaf G (rfl : (0 : ℤ) = 0) ⊤ F).val x
  let _ := x.val.isPrime
  calc
    _ = (s.val x).val := Proj.sectionsLinearEquivTwistingSheafZero_apply_apply ⊤ s x
    _ = Localization.mk (algebraMap k (MvPolynomial AttachingLabels k) c) 1 :=
      Proj.val_toSpecCoeff_appTop_apply (𝒜 := G) c x
    _ = Localization.mk F.val 1 :=
      congrArg (fun z : MvPolynomial AttachingLabels k =>
        Localization.mk z (1 : x.val.asHomogeneousIdeal.toIdeal.primeCompl))
        (SetLike.GradeZero.coe_algebraMap G c).symm
    _ = _ := (Proj.toTwistingSheaf_apply_apply (𝒜 := G) (rfl : (0 : ℤ) = 0) ⊤ F x).symm

theorem actual_native_attaching_structure_constants :
    Function.Surjective (fun c : k =>
      (Proj.toSpecCoeff (R := k) G).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) := by
  let e := Proj.sectionsLinearEquivTwistingSheafZero G ⊤
  intro s
  obtain ⟨F,hF⟩ := (actualNativeAttachingHomogeneousGroundSections k 0).surjective (e s)
  obtain ⟨c,hc⟩ := actual_attaching_grade_zero_surjective k F
  refine ⟨c,e.injective ?_⟩
  change e ((Proj.toSpecCoeff (R := k) G).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) = e s
  rw [actual_native_attaching_structure_constant_readback k c,hc]
  exact hF

end
end BiranII.NativeAttachingStructureConstants
