import BiranIIOriginalSecondSelectedCentralVerticalRestriction
import BiranIINativeSelectedAttachingDefectComparison
import BiranIINativeCentralSectionsFinite

/-! Finiteness of each actual vertical closed-adjunction section space
from the genuine upper jet comparison; the lower defect and H¹ are not
needed for this extra consequence. -/
namespace BiranII.NativeCentralVerticalFiniteFromUpper
open AlgebraicGeometry CategoryTheory Scheme.Modules
open BiranII.NativeClosedLineDiagram BiranII.NativeCentralMultiSeam
open BiranII.NativeSelectedClosedLineLinearEqualizer
open BiranII.OriginalSecondSelectedCentralVerticalRestriction
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable (k : Type u) [Field k]

theorem actual_native_central_vertical_sections_finite_from_upper
    {X B : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    (rB : B ⟶ Spec (CommRingCat.of k)) (I J : X.IdealSheafData)
    (D : B.IdealSheafData) (M : X.Modules) (L : B.Modules)
    {ι : Type v} (s : Finset ι) (coords : ι → k × k) (n : ι → ℕ) (d : ℕ)
    (hSq : ActualCentralVerticalRestrictionSquare k rX rB I J D M L)
    (hUpper : let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
      Nonempty (Γ(L,⊤) ≃ₗ[k] LinearMap.ker
        (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) (d+1)))) :
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
    Module.Finite k (nativeClosedGlobalLine J M) := by
  intro overX
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
  unfold ActualCentralVerticalRestrictionSquare at hSq
  obtain ⟨eSource,_eTarget,_hSq⟩ := hSq
  obtain ⟨ePos⟩ := hUpper
  exact Module.Finite.of_injective (eSource.trans ePos).toLinearMap (eSource.trans ePos).injective
end
end BiranII.NativeCentralVerticalFiniteFromUpper
