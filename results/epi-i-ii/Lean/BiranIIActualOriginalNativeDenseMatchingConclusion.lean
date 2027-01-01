import BiranIIActualOriginalGeometricMatchingMinimum
import BiranIIActualOriginalGeometricMatchingChoiceIndependent

/-! Same genuine dense projective matching chart, now equality for every
actual trace-line identification on the same phi. This is independent
of the separately proved signed defect maximum/codimension formula. -/
namespace BiranII.NativeOriginalSimultaneousDenseMatching
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection NativeClosedLineDiagram NativePushforwardGlobalSectionsCokernel
open OriginalOrdinaryPlaneAttachingDefects NativeAttachingTopLayerComparison NativeRetainedBinaryFormEquiv
open NativeCentralFixedOuterLayerMap NativeTopJetTraceMotion
open NativeOriginalOrdinaryMatchingTuples NativeOriginalGeometricMatchingAt
open NativeOriginalGeometricProjectiveMatching
open NativeOriginalGeometricMatchingMinimum NativeOriginalGeometricMatchingChoiceIndependent
open NativeOriginalOrdinaryInnerExactTrace
open NativeRetainedBinaryProjectiveAutomorphism NativeRetainedProjectiveTwistAction
open NativeMatrixMovedJetRows NativeMatrixMovedMatchingMinimum NativeProjectiveMatchingBigChart
open NativeMatrixMovedTraceInvariants
open JointGluing ProjectiveLabelledHyperplaneMap
open Module LinearMap
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra


def originalNativeDenseMatchingConclusion
    (k : Type u) [Field k] [Infinite k] {I : Type u} [Fintype I] [DecidableEq I]
    {X₀ : Scheme.{u}} [X₀.Over (Spec (CommRingCat.of k))]
    (M₀ : X₀.Modules)
    (R : I → Scheme.{u}) [∀ i, (R i).Over (Spec (CommRingCat.of k))]
    (j : ∀ i, R i ⟶ X₀) [∀ i, (j i).IsOver (Spec (CommRingCat.of k))]
    (_d : I → ℕ)
    (w₀ : ∀ i, R i ≅ Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k))
    (B E : I → Scheme.{u}) (rB : ∀ i, B i ⟶ Spec (CommRingCat.of k))
    (b : ∀ i, B i ⟶ E i)
    (wP : ∀ i, E i ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (D : ∀ i, (B i).IdealSheafData) (L : ∀ i, (B i).Modules)
    (bnd : ℤ) : Prop :=
    let _ : ∀ i, (B i).Over (Spec (CommRingCat.of k)) := fun i => ⟨rB i⟩
    (∀ (φ : ∀ i, (D i).subscheme ≅ R i)
      (hφ : ∀ i, (φ i).hom ≫ (R i ↘ Spec (CommRingCat.of k)) =
        (D i).subschemeι ≫ rB i)
      (eφ : ∀ i, (pullback (φ i).hom).obj ((pullback (j i)).obj M₀) ≅
        (pullback (D i).subschemeι).obj (L i)),
      bnd ≤ (finrank k (nativeOriginalGeometricMatchingAt M₀ R B j D L φ hφ eφ) : ℤ)) ∧
    ∃ (eR : ∀ i, (D i).subscheme ≅ Proj (MvPolynomial.homogeneousSubmodule
      {a : Option (Fin 2) // a ≠ none} k)),
      (∀ i, (eR i).hom ≫ projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)) =
        ((D i).subschemeι ≫ b i) ≫ wP i) ∧
      ∃ (x₀ : ProjectiveMotionVariable I → k) (Δ : ProjectiveMotionRing k I),
        MvPolynomial.eval x₀ Δ ≠ 0 ∧
        Dense (PrimeSpectrum.basicOpen Δ : Set (PrimeSpectrum (ProjectiveMotionRing k I))) ∧
        ∀ x : ProjectiveMotionVariable I → k, MvPolynomial.eval x Δ ≠ 0 →
          originalMotionBigCell (normalizedMotionMatrix x) ∧
          ∃ g : I → ((k × k) ≃ₗ[k] (k × k)),
            (∀ i z, g i z = matrixMovedPoint (normalizedMotionMatrix x) i z) ∧
            let φ (i : I) := ((eR i) ≪≫ actualRetainedProjectiveLinearIso k (g i)) ≪≫ (w₀ i).symm
            ∃ hφ : ∀ i, (φ i).hom ≫ (R i ↘ Spec (CommRingCat.of k)) =
              (D i).subschemeι ≫ rB i,
              Nonempty (∀ i, (pullback (φ i).hom).obj ((pullback (j i)).obj M₀) ≅
                (pullback (D i).subschemeι).obj (L i)) ∧
              ∀ eφ : ∀ i, (pullback (φ i).hom).obj ((pullback (j i)).obj M₀) ≅
                (pullback (D i).subschemeι).obj (L i),
                (finrank k (nativeOriginalGeometricMatchingAt M₀ R B j D L φ hφ eφ) : ℤ) = bnd

theorem actual_original_native_dense_matching_conclusion
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Infinite k]
    {I : Type u} [Fintype I] [DecidableEq I]
    {X₀ : Scheme.{u}} [X₀.Over (Spec (CommRingCat.of k))]
    (M₀ : X₀.Modules) [Module.Finite k Γ(M₀,⊤)]
    (R : I → Scheme.{u}) [∀ i, (R i).Over (Spec (CommRingCat.of k))]
    (j : ∀ i, R i ⟶ X₀) [∀ i, (j i).IsOver (Spec (CommRingCat.of k))]
    (d : I → ℕ)
    (w₀ : ∀ i, R i ≅ Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k))
    (hW : ∀ i, (w₀ i).hom ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) = (R i ↘ Spec (CommRingCat.of k)))
    (e₀ : ∀ i, (pullback (j i)).obj M₀ ≅ (pullback (w₀ i).hom).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) (d i : ℤ)))
    (B E : I → Scheme.{u}) (rB : ∀ i, B i ⟶ Spec (CommRingCat.of k))
    (b : ∀ i, B i ⟶ E i)
    (wP : ∀ i, E i ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (D : ∀ i, (B i).IdealSheafData) (L Lminus : ∀ i, (B i).Modules)
    {C : I → Type u} (F : ∀ i, Finset (C i))
    (p : ∀ i, C i → k × k) (n : ∀ i, C i → ℕ)
    (hOrd : ∀ i, OrdinaryCanonicalAttachingDefects k (rB i) (b i) (wP i)
      (D i) (L i) (Lminus i) (Finset.univ : Finset (F i))
      (fun a : F i => p i a.val) (fun a : F i => n i a.val) (d i))
    (H : Finset I → ℤ) (bnd : ℤ)
    (hMin : projectedMinimum F n p d
      (fun i => nativeFixedOldAttachingLayerMap k (j i) M₀ (d i) (w₀ i) (hW i) (e₀ i)) bnd)
    (hMax : maximumAt (defects H
      (fun i => (jetLength (fun a : F i => n i a.val) : ℤ) - tri (d i))
      (fun i => (finrank k (ker (atSites (fun a : F i => n i a.val)
        (fun a : F i => p i a.val) (d i))) : ℤ))
      (fun i => (finrank k (Targets k (fun a : F i => n i a.val) ⧸
        range (atSites (fun a : F i => n i a.val) (fun a : F i => p i a.val) (d i+1))) : ℤ))) bnd) :
    originalNativeDenseMatchingConclusion k M₀ R j d w₀ B E rB b wP D L bnd := by
  classical
  unfold originalNativeDenseMatchingConclusion
  intro overB
  let _ : ∀ i, (B i).Over (Spec (CommRingCat.of k)) := overB
  let NN (i : I) (a : F i) := n i a.val
  let PP (i : I) (a : F i) := p i a.val
  obtain ⟨_hDef,hAll,eR,hRead,x₀,Δ,hx₀,hDense,hGood⟩ :=
    actual_native_original_geometric_matching_minimum k M₀ R j d
      w₀ hW e₀ B E rB b wP D L Lminus F p n hOrd H bnd hMin hMax
  choose eI hI eTrace eB _hRead _hβ _hγ _hVal using fun i =>
    actual_native_original_ordinary_inner_exact_trace k (rB i) (b i) (wP i)
      (D i) (L i) (Lminus i) (PP i) (NN i) (d i) (hOrd i)
  let _ : ∀ i, Module.Finite k Γ(L i,⊤) := fun i => Module.Finite.equiv (eB i).symm
  refine ⟨hAll,eR,hRead,x₀,Δ,hx₀,hDense,?_⟩
  intro x hx
  obtain ⟨hcell,g,hg,hφ,eφ,hVal⟩ := hGood x hx
  refine ⟨hcell,g,hg,hφ,⟨eφ⟩,?_⟩
  intro fφ
  let φ (i : I) := ((eR i) ≪≫ actualRetainedProjectiveLinearIso k (g i)) ≪≫ (w₀ i).symm
  have hSame := actual_native_original_geometric_matching_choice_independent k M₀ R B j
    D L d eI hI eTrace φ hφ eφ fφ
  exact (congrArg (fun z : ℕ => (z : ℤ)) hSame).symm.trans hVal

end
end BiranII.NativeOriginalSimultaneousDenseMatching
