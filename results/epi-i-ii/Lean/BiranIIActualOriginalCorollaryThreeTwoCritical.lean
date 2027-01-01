import BiranIIActualOriginalInnerGamma
import BiranIIActualOriginalOuterCornersHZero
import BiranIIActualOriginalCriticalSubsetTest
import BiranIIOriginalProjectiveBaseLineFinite

/-! Paper II, Corollary 3.2, actual critical subset criterion. This direct consequence of the
existing simultaneous native family does not need to establish the unconditional degree -1
inner-plane vanishing: zero actual beta is already a hypothesis; when the twist is zero the
lower jet space is literally zero. Positive twists use the strictly checked native H0
comparison, and gamma uses its exact all-degree H1 comparison. No loss of the original selected
roster. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.JointGluing BiranII.OriginalInnerCriticalRanks
open BiranII.OriginalInnerArbitraryDefects
open BiranII.OriginalProjectiveBaseLineFinite
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.NativeSelectedMarkedDirectionCorner BiranII.NativeTopJetTraceDefects
open LinearMap Module
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_corollary_three_two_critical
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    (hProj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {Marks : ι → Type u}
    [Finite (Σ i, Marks i)] [DecidableEq (Σ i, Marks i)]
    (p : ι → (Spec (.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (.of k)))
    (distinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (P₀ : ∀ i, Marks i → k × k) (hP₀ : ∀ i, Function.Injective (P₀ i))
    (sH : Finset (Σ i, Marks i)) (nH : (Σ i, Marks i) → ℕ)
    (nV : ι → ℕ) (D₀ : InvertibleSheaf Y) (h₂ : Subsingleton (Cohomology D₀.obj 2)) :
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let _ : ∀ i, Finite (Marks i) := fun i =>
      Finite.of_injective (fun mm => (⟨i,mm⟩ : Σ j, Marks j)) (by
        intro a b h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    let _ : ∀ i, Fintype (Marks i) := fun i => Fintype.ofFinite (Marks i)
    let FOwn : ∀ i, Finset (Marks i) := fun i => Finset.univ.filter
      (fun mm => (⟨i,mm⟩ : Σ j, Marks j) ∈ sH)
    let hWeight (i : ι) : Marks i → ℕ := fun mm => nH ⟨i,mm⟩
    let q (i : ι) (a : FOwn i) := P₀ i a.val
    let n (i : ι) (a : FOwn i) := hWeight i a.val
    let T (i : ι) : ℕ := jetLength (n i)
    let a (i : ι) : ℤ := (T i : ℤ) - tri (nV i)
    (∀ i, critical (T i) (nV i)) →
    (∀ i,
      let B := (originalFiniteProjectiveCenter (q i)).blowup
      let _ : B.Over (Spec (.of k)) := ⟨originalGlobalFirstGround (q i)⟩
      Module.finrank k Γ(originalFiniteProjectiveWeightedLine (q i) (n i)
        ((nV i : ℤ)-1),⊤) = 0 ∧
      Module.finrank k (Cohomology (originalFiniteProjectiveWeightedLine (q i) (n i)
        (nV i : ℤ)) 1) = 0) →
    let I : Y.IdealSheafData := ⨅ i, (p i).ker
    let β := I.blowupToBase
    let _ : I.blowup.Over (Spec (.of k)) := ⟨β ≫ π⟩
    let L (J : Finset ι) := siteTensor ((Scheme.Modules.pullback β).obj D₀.obj)
      ((∏ i, (p i).ker ^ (nV i + if i ∈ J then 1 else 0)).comap β).sheaf
    let H (J : Finset ι) : ℤ := Module.finrank k Γ(L J,⊤)
    let χ : ℤ := (Module.finrank k (Cohomology D₀.obj 0) : ℤ) -
      (Module.finrank k (Cohomology D₀.obj 1) : ℤ) +
      (Module.finrank k (Cohomology D₀.obj 2) : ℤ) - ∑ i, (T i : ℤ)
    ∃ bnd : ℤ, maximumAt (corner H a) bnd ∧ max χ 0 ≤ bnd ∧
      (bnd = max χ 0 ↔ ∀ J, H J ≤ max χ 0 + ∑ i ∈ Finset.univ \ J, a i) ∧
      ((∀ J, H J = max (eulerCharBelow k I.blowup (L J) 3) 0) → bnd = max χ 0) := by
  classical
  intro ovY finiteMarks fintypeMarks FOwn hWeight q n T a hc hDef I β overX L H χ
  let _ : Y.Over (Spec (.of k)) := ovY
  let _ : ∀ i, Finite (Marks i) := finiteMarks
  let _ : ∀ i, Fintype (Marks i) := fintypeMarks
  let _ : I.blowup.Over (Spec (.of k)) := overX
  let _ : IsProper (Y ↘ Spec (.of k)) := inferInstanceAs (IsProper π)
  let _ : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 2 π)
  have hFrames := EPI.ExtRow.Thickening.frames_line D₀
  have hFinite := actual_original_projective_base_line_cohomology_finite k π D₀.obj hFrames hProj
  have hq (i : ι) : Function.Injective (q i) := fun x y h => Subtype.ext (hP₀ i h)
  have hBetaJet (i : ι) : Module.finrank k (ker (atSites (n i) (q i) (nV i))) = 0 := by
    by_cases hz : nV i = 0
    · rw [hz]
      let _ : Subsingleton (ker (atSites (n i) (q i) 0)) :=
        ⟨fun x y => Subtype.ext (funext fun j => Fin.elim0 j)⟩
      exact Module.finrank_zero_of_subsingleton
    · have hCast : ((nV i-1 : ℕ) : ℤ) = (nV i : ℤ)-1 := by omega
      have hCut : nV i-1+1 = nV i := by omega
      let B := (originalFiniteProjectiveCenter (q i)).blowup
      let _ : B.Over (Spec (.of k)) := ⟨originalGlobalFirstGround (q i)⟩
      have hRank : Module.finrank k Γ(originalFiniteProjectiveWeightedLine
          (q i) (n i) ((nV i-1 : ℕ) : ℤ),⊤) =
          planeDim (n i) (q i) (nV i-1+1) :=
        actual_original_inner_hZero_jet_kernel (q i) (hq i) (n i) (nV i-1)
      rw [hCast,hCut] at hRank
      exact hRank.symm.trans (hDef i).1
  have hGammaJet (i : ι) : Module.finrank k
      (Targets k (n i) ⧸ range (atSites (n i) (q i) (nV i+1))) = 0 := by
    exact (actual_original_inner_gamma (q i) (hq i) (n i) (nV i)).symm.trans (hDef i).2
  let cJet (i : ι) : ℤ := codim (range (selectedMovedTrace FOwn hWeight P₀ nV i))
  have hC : cJet = a := by
    funext i
    have h := actual_topJetTrace_signed_defect (n i) (q i) (nV i)
    change cJet i = a i + (Module.finrank k (ker (atSites (n i) (q i) (nV i))) : ℤ) -
      (Module.finrank k (Targets k (n i) ⧸ range (atSites (n i) (q i) (nV i+1))) : ℤ) at h
    rw [hBetaJet,hGammaJet] at h
    simpa only [Nat.cast_zero,add_zero,sub_zero] using h
  have hH : H = outerOnY π p D₀.obj nV := funext fun J =>
    (actual_original_outer_all_corner_hZero π p hbase distinct D₀ nV hFinite.1 J).2
  have hGlue := original_surface_simultaneous_gluing π p hbase distinct P₀ hP₀ sH nH nV
    D₀.obj hFrames hFinite.1
  unfold simultaneousGluingResult at hGlue
  obtain ⟨u,hu,_⟩ := hGlue
  have hMax : maximumAt (corner H a) u := by
    rw [hH,← hC]
    exact hu
  refine ⟨u,hMax,?_⟩
  exact actual_original_critical_subset_test π hProj p hbase distinct D₀ h₂ nV T hc u hMax

end
end BiranII.JointOrdinary
