import BiranIIActualOriginalOuterCornerEuler
import BiranIIDefects

/-! The actual critical subset criterion of Corollary 3.2 on the
literal original outer marked surface. The ordinary weighted Euler
formula supplies the lower bound from the empty corner, no assumed
generic exactness. At critical twists with zero inner defects the
same corner maximum is the value supplied by Theorem 3.1. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_original_critical_subset_test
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
      ((∀ J, H J = max (eulerCharBelow k I.blowup (L J) 3) 0) → bnd = max χ 0) := by
  classical
  intro I β overY overX χ₀ χ a L H bnd hMax
  let _ : Y.Over (Spec (.of k)) := overY
  let _ : I.blowup.Over (Spec (.of k)) := overX
  have hEuler := actual_original_outer_all_corner_euler π hProj p hp inj D₀ nV T
  have hE (J : Finset ι) : eulerCharBelow k I.blowup (L J) 3 = outerEuler χ nV a J :=
    (hEuler J).2.2 0
  have hχEmpty : eulerCharBelow k I.blowup (L ∅) 3 = χ + ∑ i, a i := by
    rw [hE,outerEuler,Finset.sdiff_empty,Finset.sum_empty,sub_zero]
  have hCoh0 : Module.finrank k (Cohomology (L ∅) 0) = Module.finrank k Γ(L ∅,⊤) :=
    (cohomologyZeroBaseLinearEquiv k I.blowup (L ∅)).finrank_eq
  obtain ⟨e₂⟩ := (hEuler ∅).2.1 0
  let _ : Subsingleton (Cohomology D₀.obj 2) := h₂
  have hZero₂ : Module.finrank k (Cohomology (L ∅) 2) = 0 :=
    e₂.finrank_eq.trans Module.finrank_zero_of_subsingleton
  have hRR : χ + ∑ i, a i ≤ H ∅ := by
    have he := hχEmpty
    change eulerCharBelow k I.blowup (L ∅) (2+1) = _ at he
    rw [eulerCharBelow_succ,eulerCharBelow_two,hCoh0,hZero₂] at he
    change _ ≤ (Module.finrank k Γ(L ∅,⊤) : ℤ)
    norm_num at he
    omega
  have hPos : 0 ≤ bnd := by
    have hJ := hMax.1 Finset.univ
    rw [corner,Finset.sdiff_self,Finset.sum_empty,sub_zero] at hJ
    have hH : 0 ≤ H Finset.univ := Int.natCast_nonneg _
    exact hH.trans hJ
  have hChi : χ ≤ bnd := by
    have hJ := hMax.1 ∅
    rw [corner,Finset.sdiff_empty] at hJ
    omega
  refine ⟨max_le hChi hPos,corner_exact_iff hMax hPos hRR,?_⟩
  intro hExact
  exact all_outer_exact hc (fun _ => rfl) hMax hPos (fun J => by
    rw [← hE J]
    exact hExact J)

end
end BiranII.JointOrdinary
