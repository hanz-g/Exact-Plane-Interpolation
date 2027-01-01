import EPIPaperICommonSymmetricWeightedClassLocus
import EPIPaperICommonSymmetricThreePMotion

/-! Realizing finitely many independent weighted bounds together with the moving-zero condition -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
open CategoryTheory.Limits
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
open Filter
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] globalSectionsBaseModule
variable {B : Type u} [AddCommGroup B] [Module K B]
open Module
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)
open TauCeti.AlgebraicGeometry.Scheme.Modules

open EPI.ActualNormalConnecting
open EPI.ActualNormalConnecting.LineExtension
attribute [local instance] cohomologyBaseModule
variable (E : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) T)
  (u v : M.obj ⟶ T)
open EPI.Incidence.Coble.CurveEuler
open AffineParameters
variable {σ : Type} (a : σ → K)
attribute [local instance 2100] AffineParameters.zariski
variable (L : InvertibleSheaf X) (w : ℕ → ℕ) (m : ℕ)
variable [IsProper (X ↘ Spec (.of K))]
attribute [local instance] row_quasi
variable [IsIntegral X] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
variable (p : Spec (.of K) ⟶ X)

section
/-! Different ideals, twists, weights, degrees and upper bounds can be imposed simultaneously -/
structure RankCondition (X : Scheme.{u}) where
  ideal : X.IdealSheafData
  twist : InvertibleSheaf X
  weights : ℕ → ℕ
  increasing : Monotone weights
  degree : ℕ
  bound : ℕ → Prop
  downward : Antitone bound

def RankCondition.holds (c : RankCondition X) (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (M : InvertibleSheaf X) (S : LineExtension.Rows M) : Prop :=
  c.bound (weightedDim K M c.ideal c.twist c.weights c.degree S)

theorem GeneralExtension.weighted [Infinite K] {ι : Type v}
    (a : GeneralExtension K M I o)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (C : ι → RankCondition X) (S : Finset ι)
    (h : ∀ i ∈ S, ∃ R : LineExtension.Rows M, (C i).holds K M R) :
    ∃ R : LineExtension.Rows M, MovingRow K M I o R ∧ ∀ i ∈ S, (C i).holds K M R := by
  obtain ⟨E⟩ := a.coordinates
  let F := fun i => boundedClass K M (C i).ideal (C i).twist (C i).weights (C i).degree (C i).bound
  have k (i : ι) (e : i ∈ S) : IsOpen {t | F i (E t)} ∧ ∃ x, F i x := by
    obtain ⟨R,u⟩ := h i e
    exact ⟨boundedClass.degreeNine _ _ _ _ p hp g d (C i).increasing (C i).downward
      E.toLinearMap,_,R,rfl,u⟩
  obtain ⟨R,y,z⟩ := a.simultaneous I o E F S k
  exact ⟨R,y,fun i e => (bounded_iff K _ _ _ _ _ R).mp (z i e)⟩
end

section
/-! The two pure rank examples need not come from the same extension -/
theorem GeneralExtension.two_ranks [Infinite K]
    (a : GeneralExtension K M I o)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (B : InvertibleSheaf X) (J : X.IdealSheafData) (k : Monotone w) (r : ℕ)
    (h₀ : ∃ S : LineExtension.Rows M, BinaryFrame.weighted S.i S.p J w (m-1) L.obj = ⊥)
    (h₁ : ∃ S : LineExtension.Rows M,
      finrank K (actualSaturatedWeightedSections (K:=K) S.i S.p J w (m-1) (B.obj ⊗ L.obj)) + r ≤ m) :
    ∃ R : LineExtension.Rows M, MovingRow K M I o R ∧
      rankPair (D₀:=⟨𝟙_ X.Modules,inferInstance⟩) (M₀:=M) K J B L R.i R.p w m r := by
  let C : Bool → RankCondition X
    | false => ⟨J,L,w,k,m-1,fun n => n = 0,by
        intro x y e
        change y = 0 → x = 0
        omega⟩
    | true => ⟨J,B ⊗ L,w,k,m-1,fun n => n + r ≤ m,by
        intro x y e
        change y + r ≤ m → x + r ≤ m
        omega⟩
  have e (i : Bool) (_ : i ∈ Finset.univ) : ∃ R : LineExtension.Rows M, (C i).holds K M R := by
    cases i
    · obtain ⟨S,k⟩ := h₀
      exact ⟨S,(weighted_zero K J L w (m-1) S).mpr k⟩
    exact h₁
  obtain ⟨R,h,f⟩ := a.weighted I o p hp g d C Finset.univ e
  exact ⟨R,h,(weighted_zero K J L w (m-1) R).mp (f false (Finset.mem_univ _)),
    f true (Finset.mem_univ _)⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
