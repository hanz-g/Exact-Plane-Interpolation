import EPIActualNativePullbackFrameAmbientSection
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-! Test a pulled section in any frame, with no chosen isomorphism
between that frame and the trivialization of the pullback. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {X Y : Scheme.{u}} {U : Y.Opens} {M : Y.Modules}

theorem pull_frame_scalar (f : X ⟶ Y)
    (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι)
    (b : Γ(M,U)) (h : ∀ s : Γ(M,U), ∃ c : Γ(Y,U), c • b = s)
    (V : X.Opens) (k : V ≤ f ⁻¹ᵁ U) :
    Function.Injective (fun c : Γ(X,V) => c • f.pullbackSectionsLE M U V k b) := by
  let a := ambientCompatibleFrameSection M U e
  obtain ⟨c,hc⟩ := h a
  let P := f.pullbackSectionsLE M U V k
  have inj : Function.Injective (fun r : Γ(X,V) => r • P a) := by
    have t := (ambientCompatibleFrameSection_bijective _ _ (pullbackOpenFrame f U M e) V k).injective
    rw [actual_pullback_open_frame_ambient_section f U M e] at t
    exact t
  intro r s z
  change r • P b = s • P b at z
  apply inj
  dsimp only
  rw [← hc,map_smulₛₗ,smul_comm r,smul_comm s,z]

theorem pull_frame_zero (f : X ⟶ Y)
    (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι)
    (b : Γ(M,U)) (h : ∀ s : Γ(M,U), ∃ c : Γ(Y,U), c • b = s)
    (V : X.Opens) (k : V ≤ f ⁻¹ᵁ U) (c : Γ(Y,U)) :
    f.pullbackSectionsLE M U V k (c • b) = 0 ↔ f.appLE U V k c = 0 := by
  rw [map_smulₛₗ]
  constructor
  · intro w
    apply pull_frame_scalar f e b h V k
    dsimp only
    rw [zero_smul]
    exact w
  · intro w
    change f.appLE U V k c • _ = _
    rw [w,zero_smul]

end
end EPI.Incidence.Coble.Hartogs
