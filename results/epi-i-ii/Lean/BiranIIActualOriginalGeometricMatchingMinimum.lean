import BiranIIActualOriginalGeometricProjectiveMatching
import BiranIIJointGeometricMinimum

/-! Transfer the already verified simultaneous original fixed-outer
rank open to the literal native M_phi on the same marked components.
All genuine attaching-scheme isomorphisms and genuine trace-line
identifications have the lower bound, and the actual projective
gluing with its actual line isomorphisms attains it on the very same
dense projective matrix chart. The printed maximum uses actual
native lower H0 and upper H1, not polynomial substitutes. -/
namespace BiranII.NativeOriginalGeometricMatchingMinimum
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection NativeClosedLineDiagram NativePushforwardGlobalSectionsCokernel
open OriginalOrdinaryPlaneAttachingDefects NativeAttachingTopLayerComparison NativeRetainedBinaryFormEquiv
open NativeCentralFixedOuterLayerMap NativeTopJetTraceMotion
open NativeOriginalOrdinaryMatchingTuples NativeOriginalGeometricMatchingAt
open NativeOriginalGeometricProjectiveMatching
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

theorem actual_native_original_geometric_matching_minimum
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
    let _ : ∀ i, (B i).Over (Spec (CommRingCat.of k)) := fun i => ⟨rB i⟩
    maximumAt (defects H
      (fun i => (jetLength (fun a : F i => n i a.val) : ℤ) - tri (d i))
      (fun i => (finrank k Γ(Lminus i,⊤) : ℤ))
      (fun i => (finrank k (Cohomology (L i) 1) : ℤ))) bnd ∧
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
            ∃ (hφ : ∀ i, (φ i).hom ≫ (R i ↘ Spec (CommRingCat.of k)) =
              (D i).subschemeι ≫ rB i)
              (eφ : ∀ i, (pullback (φ i).hom).obj ((pullback (j i)).obj M₀) ≅
                (pullback (D i).subschemeι).obj (L i)),
              (finrank k (nativeOriginalGeometricMatchingAt M₀ R B j D L φ hφ eφ) : ℤ) = bnd := by
  classical
  intro overB
  let _ : ∀ i, (B i).Over (Spec (CommRingCat.of k)) := overB
  let NN (i : I) (a : F i) := n i a.val
  let PP (i : I) (a : F i) := p i a.val
  let rFixed := fun i => nativeFixedOldAttachingLayerMap k (j i) M₀ (d i) (w₀ i) (hW i) (e₀ i)
  obtain ⟨eR,hR,eTrace,_eB,hRead,hDef,_hVals,hMatch⟩ :=
    actual_native_original_ordinary_matching_tuples k M₀ R j d w₀ hW e₀ B E rB b wP D L Lminus PP NN hOrd
  let eS (i : I) := (nativeAttachingPulledLineCoefficientIso k (rB i) (D i) (L i)
    (d i) (eR i) (hR i) (eTrace i)).trans (nativeRetainedBinaryFormEquiv k (d i)).symm
  have hβ (i : I) : (finrank k Γ(Lminus i,⊤) : ℤ) = finrank k (ker (atSites (NN i) (PP i) (d i))) := by
    obtain ⟨e⟩ := (hDef i).1
    exact congrArg (fun q : ℕ => (q : ℤ)) e.finrank_eq
  have hγ (i : I) : (finrank k (Cohomology (L i) 1) : ℤ) =
      finrank k (Targets k (NN i) ⧸ range (atSites (NN i) (PP i) (d i+1))) := by
    obtain ⟨e⟩ := (hDef i).2
    exact congrArg (fun q : ℕ => (q : ℤ)) e.finrank_eq
  have hDim (a : ∀ i, Layer k (d i) ≃ₗ[k] Layer k (d i)) :
      finrank k (nativeOriginalOrdinaryMatchingTuple M₀ B D L d rFixed eS a) =
        fixedSeamDimension d NN PP rFixed a := by
    obtain ⟨_,_,h⟩ := hMatch a
    exact h
  unfold projectedMinimum at hMin
  obtain ⟨x₀,Δ,hx₀,hDense,_hMat,hLower,hGood⟩ := hMin
  refine ⟨?_,?_,eR,hRead,x₀,Δ,hx₀,hDense,?_⟩
  · rw [funext hβ,funext hγ]
    exact hMax
  · intro φ hφ eφ
    let c (i : I) := nativeOriginalOldBinaryCoefficientIso k (j i) M₀ (d i) (w₀ i) (hW i) (e₀ i)
    let eG (i : I) := nativeActualOriginalAttachingGlueIso k (j i) M₀ (D i) (L i) (φ i) (hφ i) (eφ i)
    let a (i : I) := (c i).symm.trans ((eG i).trans (eS i))
    have hEq : nativeOriginalGeometricMatchingAt M₀ R B j D L φ hφ eφ =
        nativeOriginalOrdinaryMatchingTuple M₀ B D L d rFixed eS a :=
      actual_native_original_arbitrary_geometric_matching k M₀ R B j d w₀ hW e₀ D L eS φ hφ eφ
    have h := congrArg (fun P : Submodule k (Γ(M₀,⊤) × (∀ i, Γ(L i,⊤))) => finrank k P) hEq
    calc
      bnd ≤ (fixedSeamDimension d NN PP rFixed a : ℤ) := hLower a
      _ = (finrank k (nativeOriginalOrdinaryMatchingTuple M₀ B D L d rFixed eS a) : ℤ) :=
        congrArg (fun q : ℕ => (q : ℤ)) (hDim a).symm
      _ = _ := congrArg (fun q : ℕ => (q : ℤ)) h.symm
  · intro x hx
    obtain ⟨hcell,hVal,hReal⟩ := hGood x hx
    unfold realizedProjectiveSeam at hReal
    obtain ⟨g,hg,_hG,_hTw,hF⟩ := hReal
    let φ (i : I) := ((eR i) ≪≫ actualRetainedProjectiveLinearIso k (g i)) ≪≫ (w₀ i).symm
    choose hφ eφ hValue using fun i =>
      actual_native_original_geometric_projective_matching k (j i) M₀ (D i) (L i) (d i)
        (w₀ i) (eR i) (hW i) (hR i) (e₀ i) (eTrace i) (g i)
    let c (i : I) := nativeOriginalOldBinaryCoefficientIso k (j i) M₀ (d i) (w₀ i) (hW i) (e₀ i)
    let eG (i : I) := nativeActualOriginalAttachingGlueIso k (j i) M₀ (D i) (L i) (φ i) (hφ i) (eφ i)
    let a (i : I) := (c i).symm.trans ((eG i).trans (eS i))
    let aG := fun i => actualRetainedProjectiveBinaryAction k (g i) (d i)
    have hA : a = aG := by
      funext i
      apply LinearEquiv.ext
      intro z
      have h := hValue i ((c i).symm z)
      change eS i (eG i ((c i).symm z)) = aG i (c i ((c i).symm z)) at h
      rw [(c i).apply_symm_apply] at h
      exact h
    have hEq : nativeOriginalGeometricMatchingAt M₀ R B j D L φ hφ eφ =
        nativeOriginalOrdinaryMatchingTuple M₀ B D L d rFixed eS a :=
      actual_native_original_arbitrary_geometric_matching k M₀ R B j d w₀ hW e₀ D L eS φ hφ eφ
    rw [hA] at hEq
    have h := congrArg (fun P : Submodule k (Γ(M₀,⊤) × (∀ i, Γ(L i,⊤))) => finrank k P) hEq
    refine ⟨hcell,g,hg,hφ,eφ,?_⟩
    calc
      _ = (finrank k (nativeOriginalOrdinaryMatchingTuple M₀ B D L d rFixed eS aG) : ℤ) :=
        congrArg (fun q : ℕ => (q : ℤ)) h
      _ = (fixedSeamDimension d NN PP rFixed aG : ℤ) :=
        congrArg (fun q : ℕ => (q : ℤ)) (hDim aG)
      _ = (matrixMovedSeamDim d NN PP rFixed (normalizedMotionMatrix x) : ℤ) :=
        congrArg (fun q : ℕ => (q : ℤ)) hF
      _ = bnd := hVal

end
end BiranII.NativeOriginalGeometricMatchingMinimum
