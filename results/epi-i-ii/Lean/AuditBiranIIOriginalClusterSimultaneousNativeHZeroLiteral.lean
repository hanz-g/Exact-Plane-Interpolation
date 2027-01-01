import BiranIIOriginalClusterSimultaneousNativeHZero

namespace IIOriginalClusterSimultaneousNativeHZeroLiteral
open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPIOneMarkedRees EPIOneMarkedRees.Overlap.Fractions BiranII EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Quartet EPI.Quartet.Cluster
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalFirstSmooth
open BiranII.OriginalMovingDirectionDistinctNearRoster
open BiranII.OriginalClusterNearStrictRows
open BiranII.OriginalClusterNativeNearJetReadback
open BiranII.OriginalMovingDirectionGlobalNearDisjointness
open BiranII.NativeOfficialOrdinaryMarkedSignedKernel
open BiranII.NativeWeightedLineKernel BiranII.NativeIdealLineMultiplication
open BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z v
variable {k : Type u} [Field k] [CharZero k]
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

open BiranII.OriginalClusterActualNearSecondKernel
open BiranII.OriginalClusterNativeNearKernelPlaneSystem

open BiranII.OriginalClusterSignedTwoStagePlaneSystem
open BiranII.OriginalClusterOrderAtSigned Classical


open BiranII.OriginalClusterModifiedTotalLineHZero
open BiranII.OriginalMovingDirectionFiniteMarkedChart
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPI.Leading EPI.Collision EPI.Matching EPI.Plane EPIShared.ActualAtSitesMatrix


/- Independent raw homogeneous submodule and original row criterion. -/
omit [Fintype I] [Fintype J] in
theorem literal_homogeneous_cluster_rows
    (p : I ⊕ J → k × k) (n : I → ℕ) (o : J → Cluster k)
    (D : ℕ) (w : J → Orders) (F : PlaneForms k D) :
    F ∈ (planeSystem p n o D w).comap
        ((TauCeti.dehomogenize (R := k) (0 : Fin 3)).toLinearMap.comp
          (MvPolynomial.homogeneousSubmodule (Fin 3) k D).subtype) ↔
      (∀ i, TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val ∈
        markedIdeal (p (.inl i)) ^ n i) ∧
      ∀ j, withOrders (o j) (p (.inr j)) (w j)
        (TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val) :=
  BiranII.OriginalClusterSimultaneousNativeHZero.original_homogeneous_cluster_rows_iff p n o D w F

theorem literal_actual_original_cluster_simultaneous_native_HZero
    (p : I ⊕ J → k × k) (hp : Function.Injective p) (o : J → Cluster k) :
    ∃ (s : J → R k) (hKeep : ∀ j, MvPolynomial.eval (markCoordinate (p (.inr j))) (s j) ≠ 0)
      (a : ∀ _j : J, Fin 2 → actualReesIndex (center p))
      (e : ∀ (j : J) (i : Fin 2), Cut (center p) (a j i) (s j) ≃+*
        NativeSelectedCutRing (p (.inr j)) i (s j)),
      (∀ j, s j ≠ 0) ∧
      (∀ (j : J) (b : I ⊕ J), b ≠ .inr j → s j ∈ markedIdeal (p b)) ∧
      (∀ j i, (a j i).val = s j * markedGenerator (p (.inr j)) i) ∧
      (∀ j i f, e j i (coefficient (center p) (a j i) (s j) f) =
        nativeSelectedCutBaseCoeff (p (.inr j)) i (s j) f) ∧
      (∀ (j : J) (i : Fin 2), e j i (includeChart (center p) (a j i) (s j)
        (reesChartRatio (center p) (a j i) (a j i.rev))) =
        localizedDirectionCoefficient (p (.inr j)) i (nativeCoeff (p (.inr j)) i (s j))
          (EPI.Incidence.Coble.PlaneBlowup.slope (p (.inr j)) i)) ∧
      let _ : DecidableEq J := Classical.decEq J
      let Y := (originalFiniteProjectiveCenter p).blowup
      let π := originalGlobalFirstGround p
      let m (r : J × Fin 3) := originalSelectedNearRayMark p (.inr r.1) (s r.1)
        (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
      let I₂ : Y.IdealSheafData := ⨅ r, (m r).ker
      let X := I₂.blowup
      let β := I₂.blowupToBase
      let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
      Function.Injective (fun r : J × Fin 3 => m r (⊥ : PrimeSpectrum k)) ∧
      Pairwise (fun r r' : J × Fin 3 => Disjoint (m r).ker.support (m r').ker.support) ∧
      ∃ hCart : ∀ r, ((m r).ker.comap β).IsEffectiveCartier,
        let δ (A B : Finset (Odd o)) (T : Finset (Even o)) (j : J) : ℤ :=
          if lowers o B j then -1 else if raises o A T j then 1 else 0
        let nV (A B : Finset (Odd o)) (T : Finset (Even o)) (j : J) : ℕ :=
          (((o j).v.l : ℤ) + δ A B T j).toNat
        let nH (A B : Finset (Odd o)) (T : Finset (Even o)) (r : J × Fin 3) : ℤ :=
          (![ ((o r.1).v.p : ℤ),((o r.1).v.q : ℤ),((o r.1).v.r : ℤ)] : Fin 3 → ℤ) r.2 -
            δ A B T r.1
        let Q (n : I → ℕ) (D : ℕ) (A B : Finset (Odd o)) (T : Finset (Even o)) :=
          originalFiniteProjectiveWeightedLine p (Sum.elim n (nV A B T)) (D : ℤ)
        let C (n : I → ℕ) (D : ℕ) (A B : Finset (Odd o)) (T : Finset (Even o)) : LineBundleClass X :=
          LineBundleClass.pullback β
            (mk (⟨Q n D A B T,actual_native_cofinal_line_isInvertible _
              (actual_original_finite_projective_weighted_line_frames_and_finite
                p hp (Sum.elim n (nV A B T)) (D : ℤ)).1⟩ : InvertibleSheaf Y)) *
            (∏ r, mk (hCart r).toInvertibleSheaf ^ nH A B T r)
        let nativeBest (n : I → ℕ) (D : ℕ) (A B : Finset (Odd o)) :=
          Finset.univ.sup fun T : Finset (Even o) =>
            (LineBundleClass.eulerCharBelow k (C n D A B T) 1).toNat - fee o T
        let nativeDefect (n : I → ℕ) (D : ℕ) (B : Finset (Odd o)) :=
          nativeBest n D ∅ B + jetLength (totalWeight n o) - (tri (D+1) + inserted o B)
        let nativeCuts (n : I → ℕ) (D : ℕ) : Set ℕ :=
          {a | ∃ A B : Finset (Odd o), Disjoint A B ∧
            (nativeBest n D ∅ ∅ - nativeBest n D A ∅) +
            (nativeDefect n D ∅ - nativeDefect n D B) + spare (capacity o) A B = a}
        (∀ (n : I → ℕ) (D : ℕ) (A B : Finset (Odd o)) (T : Finset (Even o)),
          Disjoint A B →
          (∃ M : InvertibleSheaf X, mk M = C n D A B T ∧ HasNativeCofinalFrames M.obj) ∧
          (∀ N : InvertibleSheaf X, mk N = C n D A B T →
            Nonempty (Γ(N.obj,⊤) ≃ₗ[k] ((planeSystem p n o D (orderAt o A B T)).comap
              ((TauCeti.dehomogenize (R := k) (0 : Fin 3)).toLinearMap.comp
                (MvPolynomial.homogeneousSubmodule (Fin 3) k D).subtype))) ∧
              Module.finrank k Γ(N.obj,⊤) = EPI.Quartet.Cluster.hZero p n o D A B T) ∧
          LineBundleClass.eulerCharBelow k (C n D A B T) 1 =
            (EPI.Quartet.Cluster.hZero p n o D A B T : ℤ)) ∧
        (∀ (n : I → ℕ) (D : ℕ) (A B : Finset (Odd o)), Disjoint A B →
          nativeBest n D A B = best p n o D A B) ∧
        (∀ (n : I → ℕ) (D : ℕ),
          IsLeast (nativeCuts n D) (rankBound p n o D)) ∧
        (∀ (n : I → ℕ) (D : ℕ),
          (∀ A B : Finset (Odd o), Disjoint A B →
            nativeBest n D A ∅ + nativeDefect n D B ≤
              max (nativeBest n D ∅ ∅) (nativeDefect n D ∅) + spare (capacity o) A B) →
          ∀ (L : Type v) [Field L] [CharZero L], genericExact L (totalWeight n o) (D+1)) :=
  BiranII.OriginalClusterSimultaneousNativeHZero.actual_original_cluster_simultaneous_native_HZero p hp o

end
end IIOriginalClusterSimultaneousNativeHZeroLiteral
