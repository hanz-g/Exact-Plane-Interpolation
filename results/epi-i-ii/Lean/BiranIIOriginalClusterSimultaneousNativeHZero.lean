import BiranIIOriginalClusterModifiedTotalLineHZero
import EPIPaperICriticalProjectiveFormsFatPointJets
import EPIPaperIITheoremNineTwo
import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic

/-! The original marked surface is chosen once, before any row modification.
All its actual degree-zero Picard dimensions give the very same q:7 maximum
used by Theorem 9.2. The line in this theorem is expressed in total proper
and near exceptional coordinates; no strict-transform class identity is assumed. -/
namespace BiranII.OriginalClusterSimultaneousNativeHZero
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

/-- The actual degree-D homogeneous forms cut by the ORIGINAL bounded
affine row conditions, on X_0 ≠ 0. This is not a new rank condition. -/
def originalHomogeneousClusterRows (p : I ⊕ J → k × k) (n : I → ℕ)
    (o : J → Cluster k) (D : ℕ) (w : J → Orders) : Submodule k (PlaneForms k D) :=
  (planeSystem p n o D w).comap
    ((TauCeti.dehomogenize (R := k) (0 : Fin 3)).toLinearMap.comp
      (MvPolynomial.homogeneousSubmodule (Fin 3) k D).subtype)

omit [Fintype I] [Fintype J] in
theorem original_homogeneous_cluster_rows_iff
    (p : I ⊕ J → k × k) (n : I → ℕ) (o : J → Cluster k)
    (D : ℕ) (w : J → Orders) (F : PlaneForms k D) :
    F ∈ originalHomogeneousClusterRows p n o D w ↔
      (∀ i, TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val ∈
        markedIdeal (p (.inl i)) ^ n i) ∧
      ∀ j, withOrders (o j) (p (.inr j)) (w j)
        (TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val) := by
  change TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val ∈ planeSystem p n o D w ↔ _
  rw [mem_planeSystem]
  have hD : (TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val).totalDegree ≤ D :=
    (TauCeti.totalDegree_dehomogenize_le (0 : Fin 3) F.val).trans
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mp F.property).totalDegree_le
  exact ⟨fun h => h.2, fun h => ⟨hD,h⟩⟩

def originalHomogeneousClusterRowsEquiv
    (p : I ⊕ J → k × k) (n : I → ℕ) (o : J → Cluster k)
    (D : ℕ) (w : J → Orders) :
    originalHomogeneousClusterRows p n o D w ≃ₗ[k] planeSystem p n o D w := by
  let f : PlaneForms k D →ₗ[k] R k :=
    (TauCeti.dehomogenize (R := k) (0 : Fin 3)).toLinearMap.comp
      (MvPolynomial.homogeneousSubmodule (Fin 3) k D).subtype
  let g : originalHomogeneousClusterRows p n o D w →ₗ[k] planeSystem p n o D w :=
    (f.comp (originalHomogeneousClusterRows p n o D w).subtype).codRestrict _
      (fun x => x.property)
  apply LinearEquiv.ofBijective g
  constructor
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    have h' : TauCeti.dehomogenize (R := k) (0 : Fin 3) x.val.val =
        TauCeti.dehomogenize (R := k) (0 : Fin 3) y.val.val :=
      congrArg (fun z : planeSystem p n o D w => z.val) h
    exact TauCeti.dehomogenize_injOn (R := k) (0 : Fin 3) D
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mp x.val.property)
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mp y.val.property) h'
  · intro P
    have hD : P.val.totalDegree ≤ D := ((mem_planeSystem p n o D w P.val).mp P.property).1
    obtain ⟨F,hF,hEq⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq (0 : Fin 3) hD
    let G : PlaneForms k D := ⟨F,(MvPolynomial.mem_homogeneousSubmodule _ _).mpr hF⟩
    have hG : G ∈ originalHomogeneousClusterRows p n o D w := by
      change TauCeti.dehomogenize (R := k) (0 : Fin 3) F ∈ planeSystem p n o D w
      rw [hEq]
      exact P.property
    exact ⟨⟨G,hG⟩,Subtype.ext hEq⟩

/-- A single genuine degree-D class for every modification of §7, using
the original weighted first line and the actual second exceptional classes.
There is no choice of a new scheme for each degree or each test. -/
theorem actual_original_cluster_simultaneous_native_HZero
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
            Nonempty (Γ(N.obj,⊤) ≃ₗ[k] originalHomogeneousClusterRows p n o D (orderAt o A B T)) ∧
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
          ∀ (L : Type v) [Field L] [CharZero L], genericExact L (totalWeight n o) (D+1)) := by
  classical
  have hGeometry (j : J) := actual_original_finite_ordered_marked_separator_charts_with_other_ideals p hp (.inr j)
  choose s hs hKeep hOther a e hGen hCoe hRatio using hGeometry
  refine ⟨s,hKeep,a,e,hs,hOther,hGen,hCoe,hRatio,?_⟩
  intro dec Y π m I₂ X β ovY ovX
  let _ : DecidableEq J := dec
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  have h0 := actual_original_cluster_modified_total_line_hZero
    p hp o s hs a e hKeep hOther hCoe hRatio (fun _ => 0) ∅ ∅ ∅ (by simp) 0
  obtain ⟨hInj,hDisj,_,hCart,_,_⟩ := h0
  refine ⟨hInj,hDisj,hCart,?_⟩
  intro δ nV nH Q C nativeBest nativeDefect nativeCuts
  have hRows (n : I → ℕ) (D : ℕ) (A B : Finset (Odd o)) (T : Finset (Even o))
      (hAB : Disjoint A B) :
      (∃ M : InvertibleSheaf X, mk M = C n D A B T ∧ HasNativeCofinalFrames M.obj) ∧
      (∀ N : InvertibleSheaf X, mk N = C n D A B T →
        Nonempty (Γ(N.obj,⊤) ≃ₗ[k] originalHomogeneousClusterRows p n o D (orderAt o A B T)) ∧
          Module.finrank k Γ(N.obj,⊤) = EPI.Quartet.Cluster.hZero p n o D A B T) ∧
      LineBundleClass.eulerCharBelow k (C n D A B T) 1 =
        (EPI.Quartet.Cluster.hZero p n o D A B T : ℤ) := by
    have h := actual_original_cluster_modified_total_line_hZero
      p hp o s hs a e hKeep hOther hCoe hRatio n A B T hAB D
    obtain ⟨_,_,_hQ',_hCart',hRep,hSections⟩ := h
    obtain ⟨M,hM,hF⟩ := hRep
    have hM' : mk M = C n D A B T := hM
    have hRank := (hSections M hM).2
    refine ⟨⟨M,hM',hF⟩,?_,?_⟩
    · intro N hN
      obtain ⟨⟨E⟩,hE⟩ := hSections N hN
      exact ⟨⟨E.trans (originalHomogeneousClusterRowsEquiv p n o D (orderAt o A B T)).symm⟩,hE⟩
    · rw [← hM',LineBundleClass.eulerCharBelow_mk]
      change Scheme.Modules.eulerCharBelow k X M.obj (0+1) =
        (EPI.Quartet.Cluster.hZero p n o D A B T : ℤ)
      simp only [Scheme.Modules.eulerCharBelow_succ,Scheme.Modules.eulerCharBelow_zero,
        pow_zero,one_mul,zero_add,Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections]
      exact congrArg (fun j : ℕ => (j : ℤ)) hRank
  have hBest (n : I → ℕ) (D : ℕ) (A B : Finset (Odd o)) (hAB : Disjoint A B) :
      nativeBest n D A B = best p n o D A B := by
    change Finset.univ.sup (fun T : Finset (Even o) =>
    (LineBundleClass.eulerCharBelow k (C n D A B T) 1).toNat - fee o T) =
      Finset.univ.sup (fun T : Finset (Even o) =>
        EPI.Quartet.Cluster.hZero p n o D A B T - fee o T)
    apply Finset.sup_congr rfl
    intro T _
    rw [(hRows n D A B T hAB).2.2,Int.toNat_natCast]
  have hDefect (n : I → ℕ) (D : ℕ) (B : Finset (Odd o)) :
      nativeDefect n D B = defect p n o D B := by
    change nativeBest n D ∅ B + jetLength (totalWeight n o) - (tri (D+1) + inserted o B) = _
    exact congrArg (fun q : ℕ => q + jetLength (totalWeight n o) - (tri (D+1) + inserted o B))
      (hBest n D ∅ B (by simp))
  have hCuts (n : I → ℕ) (D : ℕ) : nativeCuts n D = rankCuts p n o D := by
    ext r
    change (∃ A B : Finset (Odd o), Disjoint A B ∧
      (nativeBest n D ∅ ∅ - nativeBest n D A ∅) +
      (nativeDefect n D ∅ - nativeDefect n D B) + spare (capacity o) A B = r) ↔ _
    change _ ↔ (∃ A B : Finset (Odd o), Disjoint A B ∧
      (best p n o D ∅ ∅ - best p n o D A ∅) +
      (defect p n o D ∅ - defect p n o D B) + spare (capacity o) A B = r)
    refine exists_congr fun A => exists_congr fun B => and_congr_right fun _ => ?_
    rw [hBest n D ∅ ∅ (by simp),hBest n D A ∅ (by simp),hDefect n D ∅,hDefect n D B]
  refine ⟨hRows,hBest,?_,?_⟩
  · intro n D
    rw [hCuts n D]
    exact rank_minimum p n o D
  · intro n D h L _ _
    have hTest : PolynomialTest p n o D := by
      intro A B hAB
      have h' := h A B hAB
      rw [hBest n D A ∅ (by simp),hDefect n D B,
        hBest n D ∅ ∅ (by simp),hDefect n D ∅] at h'
      exact h'
    exact polynomial_gluing p n o D hp hTest L

end
end BiranII.OriginalClusterSimultaneousNativeHZero
