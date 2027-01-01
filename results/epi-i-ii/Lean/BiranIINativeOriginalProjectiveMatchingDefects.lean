import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import BiranIINativeProjectiveMatchingBigChart
import BiranIINativeTopJetTraceDefects
import BiranIINativeFixedOldAttachingLayerMap
import BiranIINativeCentralCornerFromSelectedVerticalJets

/-! The signed gluing maximum of Paper II, Section 3, with the restriction to the old attaching
line, the selected lower weighted Γ and derived H¹. The geometric identifications use the same
selected data and require no additional transversality hypothesis. -/
namespace BiranII.NativeOriginalProjectiveMatchingDefects
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII BiranII.NativeAttachingBinaryProjectiveFractions
open BiranII.NativeCentralFixedOuterLayerMap
open BiranII.NativeCentralCornerFromSelectedVerticalJets
open BiranII.NativeTopJetTraceMotion BiranII.NativeTopJetTraceDefects
open BiranII.NativeMatrixMovedJetRows BiranII.NativeMatrixMovedTraceInvariants
open BiranII.NativeMatrixMovedMatchingMinimum BiranII.NativeMatrixMovedMatchingBlock
open BiranII.NativeProjectiveMatchingBigChart
open Module LinearMap
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v w
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {Marks : ι → Type w}
local notation "GL" => (attachingGrading k)
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)

theorem actual_native_original_projective_matching_defects
    {X₀ : Scheme.{u}} [X₀.Over (Spec (CommRingCat.of k))]
    (M₀ : X₀.Modules) (hFin : Module.Finite k Γ(M₀,⊤))
    (R₀ : ι → Scheme.{u}) [∀ i,(R₀ i).Over (Spec (CommRingCat.of k))]
    (j₀ : ∀ i,R₀ i ⟶ X₀) [∀ i,(j₀ i).IsOver (Spec (CommRingCat.of k))]
    (d : ι → ℕ)
    (w₀ : ∀ i,R₀ i ≅ Proj GL)
    (hW : ∀ i,(w₀ i).hom ≫ Proj.toSpecCoeff (R := k) GL = (R₀ i ↘ Spec (CommRingCat.of k)))
    (e₀ : ∀ i,(Scheme.Modules.pullback (j₀ i)).obj M₀ ≅
      (Scheme.Modules.pullback (w₀ i).hom).obj (Proj.twistingSheaf GL (d i : ℤ)))
    (B E : ι → Scheme.{u}) (rB : ∀ i,B i ⟶ Spec (CommRingCat.of k))
    (b : ∀ i,B i ⟶ E i) (w : ∀ i,E i ⟶ Proj GP)
    (H : ∀ i,(B i).IdealSheafData) (L : ∀ i,(B i).Modules)
    (s : ∀ i,Finset (Marks i)) (n : ∀ i,Marks i → ℕ) (P₀ : ∀ i,Marks i → k × k)
    (HOld : Finset ι → ℤ) :
    let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
    let _ : Module.Finite k Γ(M₀,⊤) := hFin
    let rFixed (i : ι) := nativeFixedOldAttachingLayerMap k (j₀ i) M₀ (d i) (w₀ i) (hW i) (e₀ i)
    let NN (i : ι) (a : s i) := n i a.val
    let PP (i : ι) (a : s i) := P₀ i a.val
    let β (i : ι) := nativeActualSelectedBetaDimension k (rB i) (b i) (w i) (H i) (d i)
    let γ (i : ι) :=
      let _ : (B i).Over (Spec (CommRingCat.of k)) := ⟨rB i⟩
      finrank k (Cohomology (L i) 1)
    let a (i : ι) : ℤ := (jetLength (NN i) : ℤ)-tri (d i)
    (outerCount rFixed = HOld) →
    (∀ i,β i = finrank k (ker (atSites (NN i) (PP i) (d i)))) →
    (∀ i,γ i = finrank k (Targets k (NN i) ⧸ range (atSites (NN i) (PP i) (d i+1)))) →
    ∃ (x₀ : ProjectiveMotionVariable ι → k) (Δ : ProjectiveMotionRing k ι),
      MvPolynomial.eval x₀ Δ ≠ 0 ∧
      Dense (PrimeSpectrum.basicOpen Δ : Set (PrimeSpectrum (ProjectiveMotionRing k ι))) ∧
      originalMotionBigCell (normalizedMotionMatrix x₀) ∧
      maximumAt (defects HOld a (fun i => (β i : ℤ)) (fun i => (γ i : ℤ)))
        (matrixMovedSeamDim d NN PP rFixed (normalizedMotionMatrix x₀) : ℤ) ∧
      (∀ q : MotionVariable ι → k,
        matrixMovedSeamDim d NN PP rFixed (normalizedMotionMatrix x₀) ≤
          matrixMovedSeamDim d NN PP rFixed q) ∧
      (∀ x : ProjectiveMotionVariable ι → k, MvPolynomial.eval x Δ ≠ 0 →
        originalMotionBigCell (normalizedMotionMatrix x) ∧
        matrixMovedSeamDim d NN PP rFixed (normalizedMotionMatrix x) =
          matrixMovedSeamDim d NN PP rFixed (normalizedMotionMatrix x₀)) := by
  classical
  intro infK finOld rFixed NN PP β γ a hCount hβ hγ
  let _ : Infinite k := infK
  let _ : Module.Finite k Γ(M₀,⊤) := finOld
  let basis := Module.finBasis k Γ(M₀,⊤)
  obtain ⟨x₀,Δ,hΔ,hDense,hBig,hBest,hMin,hGood⟩ :=
    actual_original_projective_matching_dense_big_chart basis d NN PP rFixed
  have hBeta (i : ι) : fixedTraceBeta d NN PP i = β i :=
    (actual_topJetTrace_beta_dimension (NN i) (PP i) (d i)).trans (hβ i).symm
  have hCodim (i : ι) : (fixedTraceCodim d NN PP i : ℤ) = a i + β i - γ i := by
    unfold fixedTraceCodim
    simp only [a,actual_topJetTrace_signed_defect,← hβ i,← hγ i]
  let u : ℤ := matrixMovedSeamDim d NN PP rFixed (normalizedMotionMatrix x₀)
  have hBest' : bestCorner HOld (fun i => (fixedTraceCodim d NN PP i : ℤ))
      Finset.univ ∅ (u - ∑ i,(β i : ℤ)) := by
    have heq : (fun i => (fixedTraceBeta d NN PP i : ℤ)) = (fun i => (β i : ℤ)) :=
      funext fun i => congrArg (fun z : ℕ => (z : ℤ)) (hBeta i)
    rw [hCount,heq] at hBest
    exact hBest
  exact ⟨x₀,Δ,hΔ,hDense,hBig,defect_max hCodim hBest',hMin,hGood⟩
end
end BiranII.NativeOriginalProjectiveMatchingDefects
