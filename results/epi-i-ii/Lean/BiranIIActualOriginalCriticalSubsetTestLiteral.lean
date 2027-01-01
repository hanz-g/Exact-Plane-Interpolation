import BiranIIActualOriginalCriticalSubsetTest

namespace BiranII.JointOrdinary.Literal
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem literal_original_critical_subset_test
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 2 π]
    (hProj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (p : ι → (Spec (.of k) ⟶ Y))
    (hp : ∀ i, p i ≫ π = 𝟙 (Spec (.of k)))
    (inj : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (D₀ : InvertibleSheaf Y) (h₂ : Subsingleton (Cohomology D₀.obj 2))
    (nV T : ι → ℕ) (hc : ∀ i, critical (T i) (nV i)) :
    let I : Y.IdealSheafData := ⨅ i, (p i).ker
    let β := I.blowupToBase
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let _ : I.blowup.Over (Spec (.of k)) := ⟨β ≫ π⟩
    let χ₀ : ℤ := (Module.finrank k (Cohomology D₀.obj 0) : ℤ) -
      (Module.finrank k (Cohomology D₀.obj 1) : ℤ) +
      (Module.finrank k (Cohomology D₀.obj 2) : ℤ)
    let χ := χ₀ - ∑ i, (T i : ℤ)
    let a (i : ι) : ℤ := (T i : ℤ) - tri (nV i)
    let L (J : Finset ι) := siteTensor ((Scheme.Modules.pullback β).obj D₀.obj)
      ((∏ i, (p i).ker ^ (nV i + if i ∈ J then 1 else 0)).comap β).sheaf
    let H (J : Finset ι) : ℤ := Module.finrank k Γ(L J,⊤)
    ∀ bnd : ℤ, maximumAt (corner H a) bnd →
      max χ 0 ≤ bnd ∧
      (bnd = max χ 0 ↔ ∀ J, H J ≤ max χ 0 + ∑ i ∈ Finset.univ \ J, a i) ∧
      ((∀ J, H J = max (eulerCharBelow k I.blowup (L J) 3) 0) → bnd = max χ 0) :=
  actual_original_critical_subset_test π hProj p hp inj D₀ h₂ nV T hc

end
end BiranII.JointOrdinary.Literal
