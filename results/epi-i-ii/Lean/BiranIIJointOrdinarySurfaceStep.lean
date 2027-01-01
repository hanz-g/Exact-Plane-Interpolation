import BiranIIJointOrdinaryWeightedStep

/-! Closure under another stage of infinitely near points, with finite cohomology in every degree. -/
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
variable (π : Y ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 2 π]
variable (p : ι → (Spec (.of k) ⟶ Y))
variable (hp : ∀ i, p i ≫ π = 𝟙 (Spec (.of k)))
variable (inj : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))

include hp inj

theorem surface_step :
    let I := ⨅ i, (p i).ker
    IsProper (I.blowupToBase ≫ π) ∧ SmoothOfRelativeDimension 2 (I.blowupToBase ≫ π) := by
  intro I
  have _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  have _ := I.isProper_blowupToBase_of_isLocallyNoetherian
  exact ⟨inferInstance,smooth_marks π p hp inj⟩

theorem weighted_step (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q) (n : ι → ℕ) :
    let I := ⨅ i, (p i).ker
    let β := I.blowupToBase
    let H := (∏ i, (p i).ker ^ n i).comap β
    let L := siteTensor ((Scheme.Modules.pullback β).obj Q) H.sheaf
    let _ : I.blowup.Over (Spec (.of k)) := ⟨β ≫ π⟩
    IsProper (β ≫ π) ∧ SmoothOfRelativeDimension 2 (β ≫ π) ∧
      HasNativeCofinalFrames L ∧ Module.Finite k Γ(L,⊤) ∧
      ∀ q : ℕ, Module.Finite k (Cohomology L q) := by
  intro I β H L ov
  let _ : I.blowup.Over (Spec (.of k)) := ov
  obtain ⟨pr,sm⟩ := surface_step π p hp inj
  let _ : IsProper (I.blowup ↘ Spec (.of k)) := pr
  have fr : HasNativeCofinalFrames L := weighted_frames π p hp inj Q hQ n
  let _ : L.IsFinitePresentation := (actual_native_cofinal_line_finitePresentation_and_quasicoherent L fr).1
  have fin (q : ℕ) := AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper k L q
  let _ : Module.Finite k (Cohomology L 0) := fin 0
  exact ⟨pr,sm,fr,Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k I.blowup L),fin⟩

end
end BiranII.JointOrdinary
