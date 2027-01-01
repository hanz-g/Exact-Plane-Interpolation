import BiranIIActualOriginalOrdinarySurfaceOffFiniteMarks
import BiranIINativeOfficialOrdinaryMarkedWeightedEuler
import BiranIIOriginalProjectiveBaseLineFinite
import EPIThickeningCentralDivisor

/-! Paper II, §§2–3. On the very same original smooth projective
integral surface and its literal ordinary blowup at the supplied marks,
the manuscript's actual H²(Y,D₀)=0 hypothesis gives all higher
vanishing on the marked line and its exact Euler decrement. This uses
the existing official all-degree comparison, now with the off-centre
nonemptiness proved from the original surface dimensions. The original
invertible line itself supplies the cofinal frames. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open BiranII.NativeOfficialOrdinaryMarkedWeightedEuler
open BiranII.OriginalProjectiveBaseLineFinite
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_original_ordinary_surface_marked_hTwo_euler
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 2 π]
    (hProj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    {ι : Type w} [Fintype ι] (p : ι → (Spec (.of k) ⟶ Y))
    (hp : ∀ i, p i ≫ π = 𝟙 (Spec (.of k)))
    (inj : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (D₀ : InvertibleSheaf Y) (h₂ : Subsingleton (Cohomology D₀.obj 2)) :
    let I : Y.IdealSheafData := ⨅ i, (p i).ker
    let β := I.blowupToBase
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let _ : I.blowup.Over (Spec (.of k)) := ⟨β ≫ π⟩
    let χ₀ : ℤ := (Module.finrank k (Cohomology D₀.obj 0) : ℤ) -
      (Module.finrank k (Cohomology D₀.obj 1) : ℤ)
    Module.Finite k Γ(D₀.obj,⊤) ∧
      (∀ q : ℕ, Module.Finite k (Cohomology D₀.obj q)) ∧
      (∀ q : ℕ, Subsingleton (Cohomology D₀.obj (q+2))) ∧
      (∀ N : ℕ, eulerCharBelow k Y D₀.obj (N+2) = χ₀) ∧
      ∀ n : ι → ℕ,
        let K : Y.IdealSheafData := ∏ i, (p i).ker ^ n i
        let L := siteTensor ((Scheme.Modules.pullback β).obj D₀.obj) (K.comap β).sheaf
        HasNativeCofinalFrames L ∧
          (∀ q : ℕ, Module.Finite k (Cohomology L q)) ∧
          (∀ q : ℕ, Subsingleton (Cohomology L (q+2))) ∧
          ∀ N : ℕ, eulerCharBelow k I.blowup L (N+2) =
            χ₀ - (BiranII.jetLength n : ℤ) := by
  classical
  intro I β overY overX χ₀
  let _ : Y.Over (Spec (.of k)) := overY
  let _ : I.blowup.Over (Spec (.of k)) := overX
  have hFr := EPI.ExtRow.Thickening.frames_line D₀
  have hFinite := actual_original_projective_base_line_cohomology_finite k π D₀.obj hFr hProj
  have hHigher := actual_original_smooth_projective_surface_line_higher_zero
    k π inferInstance D₀.obj hFr hProj
  have hZero (q : ℕ) : Subsingleton (Cohomology D₀.obj (q+2)) := by
    cases q with
    | zero => exact h₂
    | succ q =>
      change Subsingleton (Cohomology D₀.obj (q+3))
      exact hHigher q
  have hχ (N : ℕ) : eulerCharBelow k Y D₀.obj (N+2) = χ₀ := by
    induction N with
    | zero => exact eulerCharBelow_two k D₀.obj
    | succ N ih =>
      change eulerCharBelow k Y D₀.obj ((N+2)+1) = χ₀
      let _ : Subsingleton (Cohomology D₀.obj (N+2)) := hZero N
      have hz : Module.finrank k (Cohomology D₀.obj (N+2)) = 0 :=
        Module.finrank_zero_of_subsingleton
      rw [eulerCharBelow_succ,ih,hz,Nat.cast_zero,mul_zero,add_zero]
  have hNe := actual_original_surface_off_finite_marks_nonempty π p hp inj
  refine ⟨hFinite.1,hFinite.2,hZero,hχ,?_⟩
  intro n K L
  have e := actual_native_official_ordinary_marked_weighted_euler π p hp inj hNe D₀.obj hFr n
  refine ⟨e.1,e.2.1,?_,?_⟩
  · intro q
    obtain ⟨equiv⟩ := e.2.2.1 q
    let _ : Subsingleton (Cohomology D₀.obj (q+2)) := hZero q
    exact equiv.injective.subsingleton
  · intro N
    exact (e.2.2.2 N).trans (congrArg (fun a : ℤ => a - (BiranII.jetLength n : ℤ)) (hχ N))

end
end BiranII.JointOrdinary
