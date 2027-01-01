import BiranIIActualOriginalOuterCornerEuler

namespace BiranII.JointOrdinary.Literal
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open BiranII.NativeOfficialOrdinaryMarkedWeightedEuler
open BiranII.OriginalProjectiveBaseLineFinite
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem literal_original_outer_all_corner_euler
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 2 π]
    (hProj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (p : ι → (Spec (.of k) ⟶ Y))
    (hp : ∀ i, p i ≫ π = 𝟙 (Spec (.of k)))
    (inj : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (D₀ : InvertibleSheaf Y) (nV T : ι → ℕ) :
    let I : Y.IdealSheafData := ⨅ i, (p i).ker
    let β := I.blowupToBase
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let _ : I.blowup.Over (Spec (.of k)) := ⟨β ≫ π⟩
    let χ₀ : ℤ := (Module.finrank k (Cohomology D₀.obj 0) : ℤ) -
      (Module.finrank k (Cohomology D₀.obj 1) : ℤ) +
      (Module.finrank k (Cohomology D₀.obj 2) : ℤ)
    let χ := χ₀ - ∑ i, (T i : ℤ)
    let a (i : ι) : ℤ := (T i : ℤ) - tri (nV i)
    ∀ J : Finset ι,
      let K : Y.IdealSheafData := ∏ i, (p i).ker ^ (nV i + if i ∈ J then 1 else 0)
      let L := siteTensor ((Scheme.Modules.pullback β).obj D₀.obj) (K.comap β).sheaf
      (∀ q : ℕ, Module.Finite k (Cohomology L q)) ∧
      (∀ q : ℕ, Nonempty (Cohomology L (q+2) ≃ₗ[k] Cohomology D₀.obj (q+2))) ∧
      (∀ N : ℕ, eulerCharBelow k I.blowup L (N+3) = outerEuler χ nV a J) :=
  actual_original_outer_all_corner_euler π hProj p hp inj D₀ nV T

end
end BiranII.JointOrdinary.Literal
