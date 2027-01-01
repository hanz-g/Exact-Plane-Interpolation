import BiranIIOriginalClusterSignedUpperEndpoint
import BiranIIOriginalFiniteTwoStageWeightedSignedClass
import BiranIIOriginalClusterActualExceptionalPrimeRoster
import BiranIIOriginalFiniteTwoStageRealIntersection
import BiranIINativeRealLineSectionIntersection
import BiranIINativeIsoGroundGlobalSections

/-! Same actual original full retained roster and one canonical signed line for both q:13
endpoints. The upper endpoint is transported from the original signed upper result by the actual
equality of Picard classes. The empty endpoint uses the actual extended real pairing and native
effective-divisor theorem, not a new rank computation. -/
namespace BiranII.OriginalClusterSignedSameLineEndpoints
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
open scoped AlgebraicGeometry BigOperators TensorProduct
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
open BiranII.OriginalClusterSignedUpperEndpoint
open BiranII.OriginalFiniteTwoStageWeightedSignedClass
open BiranII.OriginalClusterActualExceptionalPrimeRoster
open BiranII.OriginalFiniteTwoStageSignedPicardIntersection
open BiranII.OriginalFiniteTwoStageRealIntersection
open BiranII.NativeRealLineSectionIntersection
open BiranII.NativeIsoGroundGlobalSections
open TauCeti.AlgebraicGeometry.Chow
open TopologicalSpace
private theorem actual_same_class_upper_endpoint
    (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    (M M' : InvertibleSheaf X) (hClass : mk M = mk M')
    (len size : ℕ) (hHigh' : ∀ j : ℕ, Subsingleton (Cohomology M'.obj (j+1)))
    (hRank' : Module.finrank K Γ(M'.obj,⊤) + len = size) :
    (∀ j : ℕ, Subsingleton (Cohomology M.obj (j+1))) ∧
    Module.finrank K Γ(M.obj,⊤) + len = size ∧
    Scheme.Modules.eulerCharBelow K X M.obj 2 = (Module.finrank K Γ(M.obj,⊤) : ℤ) := by
  obtain ⟨e⟩ := mk_eq_mk_iff.mp hClass
  have hHigh (j : ℕ) : Subsingleton (Cohomology M.obj (j+1)) :=
    (cohomologyBaseLinearEquivOfIso K e (j+1)).toEquiv.subsingleton_congr.mpr (hHigh' j)
  have hRank : Module.finrank K Γ(M.obj,⊤) =
      Module.finrank K Γ(M'.obj,⊤) :=
    (nativeActualModuleIsoGroundSections K e).finrank_eq
  refine ⟨hHigh,by rw [hRank]; exact hRank',?_⟩
  let _ : Subsingleton (Cohomology M.obj 1) := hHigh 0
  have hOne : Module.finrank K (Cohomology M.obj 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [eulerCharBelow_two,hOne]
  simp

theorem actual_original_cluster_signed_same_line_endpoints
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
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ) (hn : ∀ r, -1 ≤ nH r) (D : ℕ) :
    let n₁ : I ⊕ J → ℕ := Sum.elim n nV
    let w (j : J) : Orders := ⟨nV j,(nH (j,0)).toNat,(nH (j,1)).toNat,(nH (j,2)).toNat⟩
    let I₁ := originalFiniteProjectiveCenter p
    let Y := I₁.blowup
    let β₁ := I₁.blowupToBase
    let π := originalGlobalFirstGround p
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (.inr r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let I₂ : Y.IdealSheafData := ⨅ r, (m r).ker
    let X := I₂.blowup
    let β := I₂.blowupToBase
    let Q := originalFiniteProjectiveWeightedLine p n₁ D
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∃ (hInt : IsIntegral X) (hNoeth : IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
      (hdim : topologicalKrullDim X ≤ 2)
      (hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β₁).IsEffectiveCartier)
      (hCart₂ : ∀ r, ((m r).ker.comap β).IsEffectiveCartier)
      (hQ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y Q) (M : InvertibleSheaf X),
      let _ : IsIntegral X := hInt
      let _ : IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      mk M = LineBundleClass.pullback β (mk (⟨Q,hQ⟩ : InvertibleSheaf Y)) *
        (∏ r, mk (hCart₂ r).toInvertibleSheaf ^ nH r) ∧
      mk M = originalFiniteTwoStageSignedClass p m hCart₁ hCart₂ (D : ℤ)
        (fun i => (n₁ i : ℤ)) nH ∧
      HasNativeCofinalFrames M.obj ∧
      Nonempty (Γ(M.obj,⊤) ≃ₗ[k] planeSystem p n o D w) ∧
      (∀ j : ℕ, Module.Finite k (Cohomology M.obj j)) ∧
      (∀ j : ℕ, Subsingleton (Cohomology M.obj (j+2))) ∧
      2 * Scheme.Modules.eulerCharBelow k X M.obj 2 =
        2 * ((D+2).choose 2 : ℤ) -
          (∑ i, (n₁ i : ℤ)*((n₁ i : ℤ)+1)) - ∑ r, nH r * (nH r+1) ∧
      (∀ (R₀ : ℝ) (aV : I ⊕ J → ℝ) (aH : J × Fin 3 → ℝ),
        let N := originalFiniteTwoStageRealClass p m hCart₁ hCart₂ R₀ aV aH
        (∀ η : CodimensionOnePoint X, 0 ≤
          (classIntersectionForm k hdim).baseChange ℝ N
            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
        R₀ * (D : ℝ) - (∑ i, aV i * (n₁ i : ℝ)) - ∑ r, aH r * (nH r : ℝ) < 0 →
        Subsingleton Γ(M.obj,⊤) ∧ Module.finrank k Γ(M.obj,⊤) = 0) ∧
      (EPI.Quartet.Criteria.PlaneNef (EPI.Quartet.Criteria.above n) o
        (EPI.Quartet.Criteria.shiftMarks w (fun _ => true)) (fun _ => true) p →
        EPI.Quartet.Criteria.normSq
          (EPI.Quartet.Criteria.vector (EPI.Quartet.Criteria.above n)
            (EPI.Quartet.Criteria.shiftMarks w (fun _ => true))) < (D+3)^2 →
        (∀ j : ℕ, Subsingleton (Cohomology M.obj (j+1))) ∧
        Module.finrank k Γ(M.obj,⊤) + BiranII.jetLength (EPI.Quartet.Criteria.vector n w) =
          BiranII.tri (D+1) ∧
        Scheme.Modules.eulerCharBelow k X M.obj 2 = (Module.finrank k Γ(M.obj,⊤) : ℤ)) := by
  classical
  intro n₁ w I₁ Y β₁ π m I₂ X β Q ovY ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  obtain ⟨hbase,hInj,hInt,hNoeth,hFact,_⟩ :=
    actual_original_labelled_cluster_exceptional_prime_roster p hp
      (Sum.inr : J → I ⊕ J) (fun _ _ h => Sum.inr.inj h)
      o s a e hKeep hCoe hRatio
  obtain ⟨_hInt',hProj,_hFact',hdim,hCart₁,hCart₂,hPair⟩ :=
    actual_original_finite_two_stage_real_intersection p hp m hbase hInj
  let _ : IsIntegral X := hInt
  let _ : IsNoetherian X := hNoeth
  let _ : X.IsProjectiveOver k := hProj
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
  obtain ⟨hQ,hCart,M,hRaw,hFrame,hSections,hFin,hHigher,hχ⟩ :=
    actual_original_cluster_signed_two_stage_cohomology p hp o s hs a e hKeep hOther
      hCoe hRatio n nV nH hn D
  let L : LineBundleClass X :=
    LineBundleClass.pullback β (mk (⟨Q,hQ⟩ : InvertibleSheaf Y)) *
      (∏ r, mk (hCart₂ r).toInvertibleSheaf ^ nH r)
  have hClass : mk M = L := by
    have hP : (∏ r : J × Fin 3, mk (hCart r).toInvertibleSheaf ^ nH r) =
        ∏ r : J × Fin 3, mk (hCart₂ r).toInvertibleSheaf ^ nH r :=
      Finset.prod_congr rfl (fun _ _ => rfl)
    exact hRaw.trans (congrArg (fun T => LineBundleClass.pullback β
      (mk (⟨Q,hQ⟩ : InvertibleSheaf Y)) * T) hP)
  let C := originalFiniteTwoStageSignedClass p m hCart₁ hCart₂ (D : ℤ)
    (fun i => (n₁ i : ℤ)) nH
  have hC : mk M = C := hClass.trans
    (actual_original_finite_two_stage_weighted_signed_class p hp m n₁ D nH hQ hCart₁ hCart₂)
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,hQ,M,?_⟩
  intro intX noethX projX factX
  refine ⟨hClass,hC,hFrame,hSections,hFin,hHigher,hχ,?_,?_⟩
  · intro R₀ aV aH N hnef hneg
    have hVal : (classIntersectionForm k hdim).baseChange ℝ N
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul C) =
        R₀ * (D : ℝ) - (∑ i, aV i * (n₁ i : ℝ)) - ∑ r, aH r * (nH r : ℝ) := by
      have h := hPair R₀ aV aH (D : ℤ) (fun i => (n₁ i : ℤ)) nH
      push_cast at h
      exact h
    have hNeg : (classIntersectionForm k hdim).baseChange ℝ N
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk M)) < 0 := by
      rw [hC,hVal]
      exact hneg
    let _ : Subsingleton Γ(M.obj,⊤) :=
      actual_native_real_negative_line_intersection_no_sections k hdim N M hnef hNeg
    exact ⟨inferInstance,Module.finrank_zero_of_subsingleton⟩
  · intro hNef hBig
    obtain ⟨hQ',hCart',M',hRaw',_hFrame',_hSections',_hFin',hHigher',hRank',_hEuler'⟩ :=
      actual_original_cluster_signed_upper_endpoint p hp o s hs a e hKeep hOther
        hCoe hRatio n nV nH hn D hNef hBig
    have hClass' : mk M' = L := by
      have hP : (∏ r : J × Fin 3, mk (hCart' r).toInvertibleSheaf ^ nH r) =
          ∏ r : J × Fin 3, mk (hCart₂ r).toInvertibleSheaf ^ nH r :=
        Finset.prod_congr rfl (fun _ _ => rfl)
      have hRaw'' : mk M' = LineBundleClass.pullback β (mk (⟨Q,hQ⟩ : InvertibleSheaf Y)) *
          (∏ r, mk (hCart' r).toInvertibleSheaf ^ nH r) := hRaw'
      exact hRaw''.trans (congrArg (fun T => LineBundleClass.pullback β
        (mk (⟨Q,hQ⟩ : InvertibleSheaf Y)) * T) hP)
    exact actual_same_class_upper_endpoint k M M' (hClass.trans hClass'.symm)
      _ _ hHigher' hRank'

end
end BiranII.OriginalClusterSignedSameLineEndpoints
