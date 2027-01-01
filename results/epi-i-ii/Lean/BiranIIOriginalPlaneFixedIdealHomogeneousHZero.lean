import BiranIIOriginalSelectedPlaneHomogeneousSections
import BiranIINativeGroundSectionsKernel
import BiranIINativeClosedIdealLineExact
import BiranIIOriginalPlaneNonnegativeEulerInputs

/-! II Lemma 10.2. The homogeneous degree spaces of a SINGLE actual ideal
on the original plane are the native closed-trace kernel of the literal
homogeneous polynomial sections. Their actual ideal-tensored global
sections are identified with this actual kernel, compatibly with the
native ideal inclusion. No ordinary fat-point or finite-depth ansatz. -/
namespace BiranII.OriginalPlaneFixedIdealHomogeneous
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.CriticalProjectiveX0WeightFrame
open BiranII.OriginalSelectedPlaneHomogeneousSections
open BiranII.NativeGroundSectionsKernel BiranII.NativeClosedIdealLineExact
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeClosedLineDiagram
open BiranII.NativeIdealLineMultiplication BiranII.OriginalPlaneNonnegativeEulerInputs
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

def originalPlaneFixedIdealForms (k : Type u) [Field k]
    (K : (originalPlane k).IdealSheafData) (d : ℕ) :
    Submodule k (planeGrading k d) :=
  let _ : (originalPlane k).Over (Spec (.of k)) := ⟨Proj.toSpecCoeff (planeGrading k)⟩
  let Q := Proj.twistingSheaf (planeGrading k) (d : ℤ)
  let v := nativeActualGroundSectionsMap k (nativePushPullLineUnit K.subschemeι Q)
  LinearMap.ker (v.comp (actualOriginalFin3HomogeneousGroundSections k d).toLinearMap)

theorem actual_original_plane_fixed_ideal_mem_forms (k : Type u) [Field k]
    (K : (originalPlane k).IdealSheafData) (d : ℕ) (f : planeGrading k d) :
    f ∈ originalPlaneFixedIdealForms k K d ↔
      (nativePushPullLineUnit K.subschemeι (Proj.twistingSheaf (planeGrading k) (d : ℤ))).app ⊤
        (Proj.toTwistingSheaf (planeGrading k) (rfl : (d : ℤ) = d) ⊤ f) = 0 := by
  rfl

theorem actual_original_plane_fixed_ideal_homogeneous_hZero (k : Type u) [Field k]
    (K : (originalPlane k).IdealSheafData) (d : ℕ) :
    let _ : (originalPlane k).Over (Spec (.of k)) := ⟨Proj.toSpecCoeff (planeGrading k)⟩
    let Q := Proj.twistingSheaf (planeGrading k) (d : ℤ)
    ∃ e : Γ(siteTensor Q K.sheaf,⊤) ≃ₗ[k] originalPlaneFixedIdealForms k K d,
      ∀ s : Γ(siteTensor Q K.sheaf,⊤),
        (e s).val = (actualOriginalFin3HomogeneousGroundSections k d).symm
          ((nativeIdealLineMultiplication K Q).app ⊤ s) := by
  classical
  intro overP Q
  let _ : (originalPlane k).Over (Spec (.of k)) := overP
  let V := (nativeActualGroundSectionsMap k (nativePushPullLineUnit K.subschemeι Q))
  let hQ : HasNativeCofinalFrames Q := actual_original_plane_nonnegative_cofinal k d
  obtain ⟨hz,hExact⟩ := actual_native_closed_ideal_line_shortExact K Q hQ
  let S := ShortComplex.mk (nativeIdealLineMultiplication K Q)
    (nativePushPullLineUnit K.subschemeι Q) hz
  obtain ⟨e₀,he₀⟩ := actual_native_ground_sections_kernel k S hExact
  let E := actualOriginalFin3HomogeneousGroundSections k d
  let W := LinearMap.ker V
  let F := originalPlaneFixedIdealForms k K d
  have hmem (x : planeGrading k d) : x ∈ F ↔ V (E x) = 0 := Iff.rfl
  let φ : W →ₗ[k] F :=
    (E.symm.toLinearMap.comp W.subtype).codRestrict F (fun s => by
      apply (hmem _).mpr
      change V (E (E.symm s.val)) = 0
      rw [E.apply_symm_apply]
      exact LinearMap.mem_ker.mp s.property)
  have hφ : Function.Bijective φ := by
    constructor
    · intro s t h
      apply Subtype.ext
      exact E.symm.injective (congrArg Subtype.val h)
    · intro t
      let s : W := ⟨E t.val,LinearMap.mem_ker.mpr ((hmem _).mp t.property)⟩
      exact ⟨s,Subtype.ext (E.symm_apply_apply t.val)⟩
  let e₁ := LinearEquiv.ofBijective φ hφ
  let e : Γ(siteTensor Q K.sheaf,⊤) ≃ₗ[k] F := e₀.trans e₁
  refine ⟨e,?_⟩
  intro s
  change E.symm (e₀ s).val = E.symm ((nativeIdealLineMultiplication K Q).app ⊤ s)
  exact congrArg E.symm (he₀ s)

end
end BiranII.OriginalPlaneFixedIdealHomogeneous
