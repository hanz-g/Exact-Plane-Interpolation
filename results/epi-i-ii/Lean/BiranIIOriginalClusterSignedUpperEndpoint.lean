import BiranIIOriginalClusterSignedTwoStageCohomology
import EPI.NearHigh

/-! The actual signed two-stage upper endpoint of q:13, using
the constructive near-point upper-endpoint theorem instead of a new
surface vanishing theorem. The positive-shifted CLIPPED orders are
explicit, not silently identified with C−K at negative-one marks.
All Γ/χ/higher cohomology are the same actual signed line. -/
namespace BiranII.OriginalClusterSignedUpperEndpoint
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
universe u w z
variable {k : Type u} [Field k] [CharZero k]
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

open BiranII.OriginalClusterActualNearSecondKernel
open BiranII.OriginalClusterNativeNearKernelPlaneSystem

open BiranII.OriginalClusterSignedTwoStagePlaneSystem
open BiranII.OriginalFiniteCanonicalFirstSignedClass
open BiranII.OriginalFiniteTwoStageSignedEuler

open BiranII.OriginalClusterSignedTwoStageCohomology
open EPI.Quartet.Criteria EPI.Endpoint EPI.Collision

/-- The signed orders in the actual near marks are at least −1. Clipping
−1 leaves the double length unchanged because the signed product is zero. -/
private theorem double_actual_clipped_length
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ) (hn : ∀ r, -1 ≤ nH r) :
    let n₁ : I ⊕ J → ℕ := Sum.elim n nV
    let w (j : J) : Orders := ⟨nV j,(nH (j,0)).toNat,(nH (j,1)).toNat,(nH (j,2)).toNat⟩
    2 * (BiranII.jetLength (EPI.Quartet.Criteria.vector n w) : ℤ) =
      (∑ i, (n₁ i : ℤ)*((n₁ i : ℤ)+1)) + ∑ r, nH r * (nH r+1) := by
  intro n₁ w
  have hTri (a : ℕ) : (2 : ℤ) * (BiranII.tri a : ℤ) = (a : ℤ)*((a : ℤ)+1) := by
    exact_mod_cast BiranII.tri_double a
  have hNear (r : J × Fin 3) :
      ((nH r).toNat : ℤ) * (((nH r).toNat : ℤ)+1) = nH r * (nH r+1) := by
    by_cases hr : 0 ≤ nH r
    · rw [Int.toNat_of_nonneg hr]
    · have he : nH r = -1 := by have hh := hn r; omega
      rw [he]
      norm_num
  rw [EPI.Quartet.Criteria.new_length]
  simp only [BiranII.jetLength,EPI.Quartet.Criteria.charges,w,Nat.cast_add,Nat.cast_sum,mul_add,
    Finset.mul_sum,hTri,hNear,Fintype.sum_sum_type,Fintype.sum_prod_type,n₁,Sum.elim_inl,
    Sum.elim_inr,Fin.sum_univ_three,Finset.sum_add_distrib]
  ring

theorem actual_original_cluster_signed_upper_endpoint
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (o : J → Cluster k) (s : J → R k) (hs : ∀ j, s j ≠ 0)
    (a : ∀ _j : J, Fin 2 → actualReesIndex (center p))
    (e : ∀ (j : J) (i : Fin 2), Cut (center p) (a j i) (s j) ≃+*
      NativeSelectedCutRing (p (.inr j)) i (s j))
    (hKeep : ∀ j, MvPolynomial.eval (markCoordinate (p (.inr j))) (s j) ≠ 0)
    (hOther : ∀ (j : J) (b : I ⊕ J), b ≠ .inr j → s j ∈ markedIdeal (p b))
    (hCoe : ∀ j i f, e j i (coefficient (center p) (a j i) (s j) f) =
      nativeSelectedCutBaseCoeff (p (.inr j)) i (s j) f)
    (hRatio : ∀ (j : J) (i : Fin 2), e j i (includeChart (center p) (a j i) (s j)
        (reesChartRatio (center p) (a j i) (a j i.rev))) =
      localizedDirectionCoefficient (p (.inr j)) i (nativeCoeff (p (.inr j)) i (s j))
        (EPI.Incidence.Coble.PlaneBlowup.slope (p (.inr j)) i))
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ) (hn : ∀ r, -1 ≤ nH r) (D : ℕ)
    (hNef : let w (j : J) : Orders := ⟨nV j,(nH (j,0)).toNat,(nH (j,1)).toNat,(nH (j,2)).toNat⟩
      EPI.Quartet.Criteria.PlaneNef (EPI.Quartet.Criteria.above n) o
        (EPI.Quartet.Criteria.shiftMarks w (fun _ => true)) (fun _ => true) p)
    (hBig : let w (j : J) : Orders := ⟨nV j,(nH (j,0)).toNat,(nH (j,1)).toNat,(nH (j,2)).toNat⟩
      EPI.Quartet.Criteria.normSq
        (EPI.Quartet.Criteria.vector (EPI.Quartet.Criteria.above n)
          (EPI.Quartet.Criteria.shiftMarks w (fun _ => true))) < (D+3)^2) :
    let n₁ : I ⊕ J → ℕ := Sum.elim n nV
    let w (j : J) : Orders := ⟨nV j,(nH (j,0)).toNat,(nH (j,1)).toNat,(nH (j,2)).toNat⟩
    let Y := (originalFiniteProjectiveCenter p).blowup
    let π := originalGlobalFirstGround p
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (.inr r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let I₂ : Y.IdealSheafData := ⨅ r, (m r).ker
    let X := I₂.blowup
    let β := I₂.blowupToBase
    let Q := originalFiniteProjectiveWeightedLine p n₁ D
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∃ (hQ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y Q)
      (hCart : ∀ r, ((m r).ker.comap β).IsEffectiveCartier) (M : InvertibleSheaf X),
      mk M = LineBundleClass.pullback β (mk (⟨Q,hQ⟩ : InvertibleSheaf Y)) *
        (∏ r, mk (hCart r).toInvertibleSheaf ^ nH r) ∧
      HasNativeCofinalFrames M.obj ∧
      Nonempty (Γ(M.obj,⊤) ≃ₗ[k] planeSystem p n o D w) ∧
      (∀ j : ℕ, Module.Finite k (Cohomology M.obj j)) ∧
      (∀ j : ℕ, Subsingleton (Cohomology M.obj (j+1))) ∧
      Module.finrank k Γ(M.obj,⊤) + BiranII.jetLength (EPI.Quartet.Criteria.vector n w) =
        BiranII.tri (D+1) ∧
      Scheme.Modules.eulerCharBelow k X M.obj 2 = (Module.finrank k Γ(M.obj,⊤) : ℤ) := by
  classical
  intro n₁ w Y π m I₂ X β Q ovY ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  obtain ⟨hQ,hCart,M,hClass,hFrame,⟨EG⟩,hFin,hHigher,hχ⟩ :=
    actual_original_cluster_signed_two_stage_cohomology p hp o s hs a e hKeep hOther
      hCoe hRatio n nV nH hn D
  have hSupp : EPI.Quartet.Criteria.Supported w (fun _ => true) := by
    intro j h
    cases h
  have hRank := EPI.Adjoint.Near.upper_endpoint p n o w (fun _ => true) hp hNef hSupp hBig
  change Module.finrank k (planeSystem p n o D w) +
      BiranII.jetLength (EPI.Quartet.Criteria.vector n w) = BiranII.tri (D+1) at hRank
  have hRankM : Module.finrank k Γ(M.obj,⊤) +
      BiranII.jetLength (EPI.Quartet.Criteria.vector n w) = BiranII.tri (D+1) := by
    rw [EG.finrank_eq]
    exact hRank
  have hRankMZ : (Module.finrank k Γ(M.obj,⊤) : ℤ) +
      (BiranII.jetLength (EPI.Quartet.Criteria.vector n w) : ℤ) = (BiranII.tri (D+1) : ℤ) := by
    exact_mod_cast hRankM
  have hCost : 2 * (BiranII.jetLength (EPI.Quartet.Criteria.vector n w) : ℤ) =
      (∑ i, (n₁ i : ℤ)*((n₁ i : ℤ)+1)) + ∑ r, nH r * (nH r+1) :=
    double_actual_clipped_length n nV nH hn
  have hChoose : ((D+2).choose 2 : ℤ) = (BiranII.tri (D+1) : ℤ) := by
    have h₁ : 2 * (D+2).choose 2 = (D+2)*(D+1) :=
      (Nat.two_mul_choose_two (D+2)).trans
        (congrArg (fun x : ℕ => (D+2)*x) (by omega))
    have h₂ : 2 * BiranII.tri (D+1) = (D+2)*(D+1) := by
      rw [BiranII.tri_double]
      ring
    exact_mod_cast (show (D+2).choose 2 = BiranII.tri (D+1) by omega)
  have hχLocal : 2 * Scheme.Modules.eulerCharBelow k X M.obj 2 =
      2 * ((D+2).choose 2 : ℤ) -
        (∑ i, (n₁ i : ℤ)*((n₁ i : ℤ)+1)) - ∑ r, nH r * (nH r+1) := hχ
  have hEuler : Scheme.Modules.eulerCharBelow k X M.obj 2 = (Module.finrank k Γ(M.obj,⊤) : ℤ) := by
    rw [hChoose] at hχLocal
    linarith only [hχLocal,hCost,hRankMZ]
  have hZero := (cohomologyZeroBaseLinearEquiv k X M.obj).finrank_eq
  have hOne : Module.finrank k (Cohomology M.obj 1) = 0 := by
    have hE := hEuler
    rw [eulerCharBelow_two] at hE
    omega
  let _ : Module.Finite k (Cohomology M.obj 1) := hFin 1
  have hOneZero : Subsingleton (Cohomology M.obj 1) := Module.finrank_zero_iff.mp hOne
  refine ⟨hQ,hCart,M,hClass,hFrame,⟨EG⟩,hFin,?_,hRankM,hEuler⟩
  intro j
  cases j with
  | zero => exact hOneZero
  | succ j => exact hHigher j

end
end BiranII.OriginalClusterSignedUpperEndpoint
