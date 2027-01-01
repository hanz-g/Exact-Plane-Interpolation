import BiranIINativeOfficialOrdinaryMarkedWeightedSections
import EPIThickeningCentralDivisor

/-! Actual one old center in Theorem A. The singleton label used by
the joint gluing theorem cuts out precisely the supplied original p.
For every nonnegative order the official blowup line's sections have
the same dimension as the literal native ideal-tensored base line.
The same projection and all weights are retained. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualSiteTensorSection
open BiranII.NativeOfficialOrdinaryMarkedWeightedSections
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_one_center_weighted_hZero_readback
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    (p : Spec (.of k) ⟶ Y) (hp : p ≫ π = 𝟙 (Spec (.of k)))
    (D : InvertibleSheaf Y) :
    let I : Y.IdealSheafData := ⨅ _ : ULift.{u} Unit, p.ker
    let β := I.blowupToBase
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let _ : I.blowup.Over (Spec (.of k)) := ⟨β ≫ π⟩
    I = p.ker ∧ ∀ j : ℕ,
      Module.finrank k Γ(siteTensor ((Scheme.Modules.pullback β).obj D.obj)
        ((p.ker^j).comap β).sheaf,⊤) =
      Module.finrank k Γ(siteTensor D.obj (p.ker^j).sheaf,⊤) := by
  classical
  intro I β ovY ovX
  let _ : Y.Over (Spec (.of k)) := ovY
  let _ : I.blowup.Over (Spec (.of k)) := ovX
  have hI : I = p.ker := by
    change (⨅ _ : ULift.{u} Unit, p.ker) = p.ker
    simp
  refine ⟨hI,?_⟩
  intro j
  let m : ULift.{u} Unit → (Spec (.of k) ⟶ Y) := fun _ => p
  have hDistinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)) :=
    fun i l _ => Subsingleton.elim i l
  have e := actual_native_official_ordinary_marked_weighted_sections_all π m
    (fun _ => hp) hDistinct D.obj (EPI.ExtRow.Thickening.frames_line D)
  have hP : (∏ i : ULift.{u} Unit, (m i).ker^j) = p.ker^j := by
    change (∏ _ : ULift.{u} Unit, p.ker^j) = p.ker^j
    simp
  have hRead : Module.finrank k Γ(siteTensor ((Scheme.Modules.pullback β).obj D.obj)
      (((∏ i : ULift.{u} Unit, (m i).ker^j).comap β).sheaf),⊤) =
      Module.finrank k Γ(siteTensor D.obj ((∏ i : ULift.{u} Unit, (m i).ker^j).sheaf),⊤) :=
    (e (fun _ => j)).2.1
  rw [hP] at hRead
  exact hRead

end
end BiranII.JointOrdinary
