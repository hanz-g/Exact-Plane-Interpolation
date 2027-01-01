import BiranIIActualOriginalCorollaryThreeTwoCritical

namespace BiranII.JointOrdinary.Literal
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

theorem literal_original_corollary_three_two_critical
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
      ((∀ J, H J = max (eulerCharBelow k I.blowup (L J) 3) 0) → bnd = max χ 0) :=
  actual_original_corollary_three_two_critical π hProj p hbase distinct P₀ hP₀ sH nH nV D₀ h₂

end
end BiranII.JointOrdinary.Literal
