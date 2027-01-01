import BiranIINativeAttachingBinaryOverlapDifference
import BiranIINativeFramedTwoOpenQuotientLift
import BiranIINativeStandardProjectivePlaneIntegral
import EPIThinProjTwistLocalFrame

/-! Every actual short exact quotient of the nonnegative native binary
twist lifts global sections. Two genuine affine frames, local integral
quotient lifts, and the proved attaching Laurent difference surjectivity. -/
namespace BiranII.NativeAttachingBinaryQuotientLift
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeAttachingBinaryProjectiveFractions BiranII.NativeAttachingBinaryProjectiveForms
open BiranII.NativeAttachingBinaryOverlapDifference
open BiranII.NativeFramedTwoOpenQuotientLift BiranII.NativeStandardProjectivePlaneIntegral
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
private theorem actual_attaching_two_labels (i : AttachingLabels) :
    i = firstAttachingLabel ∨ i = secondAttachingLabel := by
  rcases i with ⟨o,ho⟩
  cases o with
  | none => exact (ho rfl).elim
  | some a =>
    fin_cases a
    · exact Or.inl (Subtype.ext rfl)
    · exact Or.inr (Subtype.ext rfl)

theorem actual_native_attaching_binary_quotient_lift
    (k : Type u) [Field k] (n : ℕ)
    (M N : (Proj (attachingGrading k)).Modules)
    (f : Proj.twistingSheaf (attachingGrading k) (n:ℤ) ⟶ M)
    (g : M ⟶ N) (hfg : f ≫ g = 0)
    (hC : (ShortComplex.mk f g hfg).ShortExact) :
    Function.Surjective (g.app ⊤) := by
  let X : Scheme.{u} := Proj (attachingGrading k)
  let O : X.Modules := Proj.twistingSheaf (attachingGrading k) (n:ℤ)
  let C : ShortComplex X.Modules := ShortComplex.mk f g hfg
  have hC' : C.ShortExact := hC
  let _ : IsIntegral X := actual_native_labelled_coordinate_line_integral (k := k)
  let U : X.Opens := baseOpen k firstAttachingLabel
  let V : X.Opens := baseOpen k secondAttachingLabel
  have hBound : (⨆ i : AttachingLabels, baseOpen k i) ≤ U ⊔ V := by
    apply iSup_le
    intro i
    rcases actual_attaching_two_labels i with rfl | rfl
    · exact le_sup_left
    · exact le_sup_right
  have hCov : (⊤ : X.Opens) ≤ U ⊔ V :=
    (actual_attaching_coordinate_opens_cover k).symm.le.trans hBound
  have hAffine (i : AttachingLabels) : IsAffineOpen (baseOpen k i) :=
    Proj.isAffineOpen_basicOpen (attachingGrading k) _ (baseCoord_degree k i) Nat.one_pos
  let frame (i : AttachingLabels) :
      SheafOfModules.unit (baseOpen k i).toScheme.ringCatSheaf ≅ O.restrict (baseOpen k i).ι :=
    Proj.twistingSheaf.epiThinChartIso (𝒜 := attachingGrading k) (n:ℤ) (MvPolynomial.X i)
      (baseCoord_degree k i)
  exact actual_native_framed_two_open_shortExact_quotient_lift (X := X) C hC' U V hCov
    (hAffine firstAttachingLabel) (hAffine secondAttachingLabel)
    (frame firstAttachingLabel) (frame secondAttachingLabel)
    (actual_attaching_binary_overlap_difference_surjective k n)
end
end BiranII.NativeAttachingBinaryQuotientLift
