import EPIActualSiteTensorPureSection
import BiranIIJointOrdinarySmoothMarks
import EPIActualNativeFrameTransport
import BiranIINativeCofinalSiteTensorFrame
import BiranIINativeCofinalLineOfficialInvertible
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-! All nonnegative exceptional weights give a line on the next surface. This works at every stage. -/
namespace BiranII.JointOrdinary
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u w
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
variable {ι : Type w} [Fintype ι]

open Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualSiteTensorSection
open BiranII.NativeCofinalSiteTensorFrame BiranII.NativeCofinalLineOfficialInvertible
variable (π : Y ⟶ Spec (.of k)) [IsSeparated π]
variable (p : ι → (Spec (.of k) ⟶ Y))
variable (hp : ∀ i, p i ≫ π = 𝟙 (Spec (.of k)))
variable (inj : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))

include hp inj

theorem weighted_cartier (n : ι → ℕ) :
    let β := (⨅ j, (p j).ker).blowupToBase
    ((∏ j, (p j).ker ^ n j).comap β).IsEffectiveCartier := by
  intro β
  have h : (∏ j, (p j).ker.comap β).IsEffectiveCartier := by
    rw [← comap_prod,← marked_product π p hp inj]
    exact isEffectiveCartier_comap_blowupToBase _
  rw [comap_prod]
  simp only [comap_pow]
  exact TauCeti.isEffectiveCartier_prod fun j _ =>
    TauCeti.isEffectiveCartier_pow (TauCeti.isEffectiveCartier_prod_iff.mp h j (Finset.mem_univ j)) _

theorem weighted_frames (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q) (n : ι → ℕ) :
    let β := (⨅ j, (p j).ker).blowupToBase
    let H := (∏ j, (p j).ker ^ n j).comap β
    HasNativeCofinalFrames (siteTensor ((Scheme.Modules.pullback β).obj Q) H.sheaf) := by
  intro β H
  refine actual_site_tensor_has_native_cofinal_frames _ _
    (pullback_hasNativeCofinalFrames β Q hQ) (ideal_hasNativeCofinalFrames H ?_)
  intro z
  obtain ⟨U,hU,a,ha,hId⟩ := weighted_cartier π p hp inj n z
  exact ⟨U,hU,a,(Commute.isRegular_iff (fun r => mul_comm a r)).mpr ha,hId⟩

end
end BiranII.JointOrdinary
