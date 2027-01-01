import BiranIINativeCofinalLineOfficialInvertible
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-! The actual original base line D₀ on its specified π. Original
projectivity and the already used native cofinal line frames discharge
the finite base Γ, H¹ and all higher cohomology premises of the
actual original central/generic comparison. The original smooth surface
dimension gives separate actual H≥3 vanishing. No proper-to-projective
inference, no H² vanishing assumption or old-marking replacement. -/
namespace BiranII.OriginalProjectiveBaseLineFinite
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_projective_base_line_cohomology_finite
    (k : Type u) [Field k] {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k))
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (hProj : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      Y.IsProjectiveOver k) :
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    Module.Finite k Γ(D₀,⊤) ∧ (∀ q : ℕ, Module.Finite k (Cohomology D₀ q)) := by
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : Y.IsProjectiveOver k := hProj
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y D₀ :=
    actual_native_cofinal_line_isInvertible D₀ hD₀
  let _ : D₀.IsQuasicoherent := inferInstance
  let _ : D₀.IsFiniteType := inferInstance
  have hAll (q : ℕ) : Module.Finite k (Cohomology D₀ q) :=
    AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProjectiveOver k D₀ q
  let _ : Module.Finite k (Cohomology D₀ 0) := hAll 0
  exact ⟨Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k Y D₀), hAll⟩

/-- The original mathematical surface dimension is the exact native dimension.
This supplies the missing χ₂-to-full-Euler vanishing on the original line. -/
theorem actual_original_smooth_projective_surface_line_higher_zero
    (k : Type u) [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (CommRingCat.of k)) (hSmooth : SmoothOfRelativeDimension 2 π)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (hProj : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      Y.IsProjectiveOver k) :
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    ∀ d : ℕ, Subsingleton (Cohomology D₀ (d+3)) := by
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : Y.IsProjectiveOver k := hProj
  let _ : SmoothOfRelativeDimension 2 π := hSmooth
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y D₀ :=
    actual_native_cofinal_line_isInvertible D₀ hD₀
  let _ : D₀.IsQuasicoherent := inferInstance
  have hdim := TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension π (n := 2)
  intro _ d
  apply AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt k D₀ (q := d+3)
  rw [hdim]
  exact_mod_cast (show (2 : ℕ) < d+3 by omega)

end
end BiranII.OriginalProjectiveBaseLineFinite
