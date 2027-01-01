import BiranIIActualOriginalInnerSignedCost
import BiranIIActualOriginalNativeDenseMatchingConclusion

/-! A typed native receiver for the exact original simultaneous matching
conclusion, BEFORE expanding the actual old marked Rees model. It combines
the independently verified native minimum, per-component signed cost,
reverse printed maximum, and dense all-τ matching. No new geometry,
rank, finite decision or assumption. Each single native trace quotient
is elaborated only in the already strict rigid cost provider. -/
namespace BiranII.NativeOriginalRigidMatchingConclusion
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection NativeClosedLineDiagram NativePushforwardGlobalSectionsCokernel
open OriginalOrdinaryPlaneAttachingDefects NativeAttachingTopLayerComparison NativeRetainedBinaryFormEquiv
open NativeCentralFixedOuterLayerMap NativeTopJetTraceMotion
open NativeOriginalOrdinaryMatchingTuples NativeOriginalGeometricMatchingAt
open NativeOriginalGeometricProjectiveMatching
open NativeOriginalGeometricMatchingMinimum NativeOriginalSimultaneousDenseMatching NativeOriginalInnerSignedCost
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



def originalNativeRigidMatchingConclusion
    (k : Type u) [Field k] [Infinite k] {I : Type u} [Fintype I] [DecidableEq I]
    {X₀ : Scheme.{u}} [X₀.Over (Spec (CommRingCat.of k))]
    (M₀ : X₀.Modules)
    (R : I → Scheme.{u}) [∀ i, (R i).Over (Spec (CommRingCat.of k))]
    (j : ∀ i, R i ⟶ X₀) [∀ i, (j i).IsOver (Spec (CommRingCat.of k))]
    (d : I → ℕ)
    (w₀ : ∀ i, R i ≅ Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k))
    (B E : I → Scheme.{u}) (rB : ∀ i, B i ⟶ Spec (CommRingCat.of k))
    (b : ∀ i, B i ⟶ E i)
    (wP : ∀ i, E i ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (D : ∀ i, (B i).IdealSheafData) (L Lminus : ∀ i, (B i).Modules)
    (T : I → ℕ) (H : Finset I → ℤ) (bnd : ℤ) : Prop :=
    let a (i : I) : ℤ := (T i : ℤ) - tri (d i)
    let β (i : I) := nativeOriginalInnerBeta k (rB i) (Lminus i)
    let γ (i : I) := nativeOriginalInnerGamma k (rB i) (L i)
    let c (i : I) := a i + β i - γ i
    (∀ i, nativeOriginalInnerTraceCost k (rB i) (D i) (L i) = c i) ∧
    maximumAt (defects H a β γ) bnd ∧
    maximumAt (corner H c) (bnd - ∑ i, β i) ∧
    originalNativeDenseMatchingConclusion k M₀ R j d w₀ B E rB b wP D L bnd

theorem actual_original_native_rigid_matching_conclusion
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
    originalNativeRigidMatchingConclusion k M₀ R j d w₀ B E rB b wP D L Lminus
      (fun i => jetLength (fun q : F i => n i q.val)) H bnd := by
  classical
  unfold originalNativeRigidMatchingConclusion
  intro a β γ c
  have h := actual_native_original_geometric_matching_minimum k M₀ R j d
    w₀ hW e₀ B E rB b wP D L Lminus F p n hOrd H bnd hMin hMax
  have hDef : maximumAt (defects H a β γ) bnd := h.1
  refine ⟨?_,hDef,?_,?_⟩
  · intro i
    exact actual_native_original_inner_trace_signed_cost k (rB i) (b i) (wP i)
      (D i) (L i) (Lminus i) (fun q : F i => p i q.val) (fun q : F i => n i q.val)
      (d i) (hOrd i)
  · exact (actual_original_signed_defect_maximum_iff_corner H a β γ c bnd (fun _ => rfl)).mp hDef
  · exact actual_original_native_dense_matching_conclusion k M₀ R j d w₀ hW e₀
      B E rB b wP D L Lminus F p n hOrd H bnd hMin hMax

end
end BiranII.NativeOriginalRigidMatchingConclusion
