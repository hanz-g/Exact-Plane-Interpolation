import BiranIINativeCentralAttachingLineComparison
import BiranIINativeSelectedClosedLineLinearEqualizer

/-! Exact global sections of the actual retained attaching seam,
using the specified true line and ground isomorphisms. -/
namespace BiranII.NativeCentralAttachingSeamGammaDimension
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeCentralAttachingLineComparison
open BiranII.NativeAttachingBinaryProjectiveFractions
open BiranII.NativeAttachingBinaryProjectiveGroundSections
open BiranII.NativeIsoGroundGlobalSections BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeSelectedClosedLineLinearEqualizer
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_retained_attaching_seam_Gamma_finite_finrank
    (k : Type u) [Field k] {X : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    (I J : X.IdealSheafData) (M : X.Modules) (n : ℕ)
    (h : RetainedAttachingLineComparison k rX (I ⊔ J).subschemeι M n) :
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
    Module.Finite k (nativeClosedGlobalLine (I ⊔ J) M) ∧
      Module.finrank k (nativeClosedGlobalLine (I ⊔ J) M) = n+1 := by
  obtain ⟨e,hGround,⟨eLine⟩⟩ := h
  let P := Proj (attachingGrading k)
  let T := Proj.twistingSheaf (attachingGrading k) (n:ℤ)
  let R := (I ⊔ J).subscheme
  let j := (I ⊔ J).subschemeι
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  let _ : P.Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) (attachingGrading k)⟩
  let _ : R.Over (Spec (CommRingCat.of k)) := ⟨j ≫ rX⟩
  let _ : j.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let _ : e.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hGround⟩
  let E := (nativeActualPushforwardGlobalSectionsEquiv k j ((Scheme.Modules.pullback j).obj M)).trans
    ((nativeActualModuleIsoGroundSections k eLine).trans
      (nativeActualIsoPullbackGroundSections k e T).symm)
  let _ : Module.Finite k (attachingGrading k n) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg AttachingLabels k n)
  let _ : Module.Finite k Γ(T,⊤) :=
    Module.Finite.equiv (actualNativeAttachingHomogeneousGroundSections k n)
  exact ⟨Module.Finite.equiv E.symm,
    E.finrank_eq.trans (actual_native_attaching_projective_sections_finrank k n)⟩

end
end BiranII.NativeCentralAttachingSeamGammaDimension
