import BiranIIJointSimultaneousGluing
import BiranIIActualNativeInvertibleIdealSectionsAntitone
import BiranIIActualNativeOrderedConfigurationOfficialWeightedSections

/-! Paper II, Theorem 3.1: retain the actual outer blowup at all old centers and every corner
simultaneously. Transport the actual ordered configuration bounds from the generated strict Rees
surface to its original official ordinary marked blowup over the field of each configuration,
including the unconditional h0 lower bound. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.JointGluing
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeOrderedCartesianMarkedSections
open BiranII.NativeOfficialOrdinaryMarkedWeightedSections
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_outer_all_corner_hZero
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (p : ι → (Spec (.of k) ⟶ Y)) (hp : ∀ i, p i ≫ π = 𝟙 (Spec (.of k)))
    (distinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (D : InvertibleSheaf Y) (nV : ι → ℕ)
    (hFin : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Module.Finite k Γ(D.obj,⊤)) :
    let I : Y.IdealSheafData := ⨅ i, (p i).ker
    let β := I.blowupToBase
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let _ : I.blowup.Over (Spec (.of k)) := ⟨β ≫ π⟩
    ∀ T : Finset ι,
      let K : Y.IdealSheafData := ∏ i, (p i).ker ^ (nV i + if i ∈ T then 1 else 0)
      let L := siteTensor ((Scheme.Modules.pullback β).obj D.obj) (K.comap β).sheaf
      Module.Finite k Γ(L,⊤) ∧
        (Module.finrank k Γ(L,⊤) : ℤ) = outerOnY π p D.obj nV T := by
  classical
  intro I β overY overX T K L
  let _ : Y.Over (Spec (.of k)) := overY
  let _ : I.blowup.Over (Spec (.of k)) := overX
  let _ : Module.Finite k Γ(D.obj,⊤) := hFin
  let w (i : ι) := nV i + if i ∈ T then 1 else 0
  have hRead := actual_native_official_ordinary_marked_weighted_sections_all π p hp distinct
    D.obj (EPI.ExtRow.Thickening.frames_line D) w
  have hBFin : Module.Finite k Γ(siteTensor D.obj K.sheaf,⊤) :=
    (actual_native_invertible_ideal_sections_antitone D K K le_rfl).1
  have hNat : Module.finrank k Γ(L,⊤) =
      Module.finrank k Γ(siteTensor D.obj K.sheaf,⊤) := hRead.2.1
  refine ⟨hRead.2.2 hBFin,?_⟩
  exact congrArg (fun a : ℕ => (a : ℤ)) hNat


end
end BiranII.JointOrdinary
