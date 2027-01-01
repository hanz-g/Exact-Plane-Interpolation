import BiranIIOriginalClusterActualExceptionalPrimeRoster
import BiranIIOriginalFiniteTwoStagePicardCoordinates
import BiranIIOriginalFiniteTwoStageHyperplanePrimeNonnegative
import BiranIIOriginalFiniteSecondMarkedProjectivity
import BiranIIOriginalFiniteSecondMarkedFactorialDimension

/-! Actual prime classification on the original marked plane blown up at
the same labelled first-near centers. Strict and near exceptional
classes have their actual signed coordinates. Every other actual prime
has nonnegative degree and nonnegative total-exceptional orders, using
actual distinct-prime intersection positivity, not an assumed
classification of plane curves. This is the missing reverse nef step
with arbitrary retained original center subroster. -/
namespace BiranII.OriginalLabelledClusterPrimeTotalCoordinates
open BiranII.OriginalClusterOfficialStrictTotalGlobal
open BiranII.OriginalClusterTotalProperCartier
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.OriginalClusterNearOfficialLocalProduct
open BiranII.NativeMarkedStrictProductGluing
open EPIPaperI.OriginalLabelledPointDisjointness
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData TopologicalSpace
open EPIOneMarkedRees BiranII EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Quartet EPI.Quartet.Cluster
open EPI.Incidence.Coble.PlaneBlowup
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionPrincipalRoster
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionDistinctNearRoster
open BiranII.OriginalClusterNearStrictRows
open BiranII.OriginalClusterNativeNearJetReadback
open BiranII.OriginalMovingDirectionGlobalNearDisjointness
open BiranII.NativeOriginalClusterNearRegularPair
open BiranII.NativeOriginalClusterNearKernelPair
open BiranII.NativeClusterNearOwnPrincipalCentre
open BiranII.OriginalClusterActualNearOwnPrincipalCentre
open BiranII.OriginalClusterNearRefinedRadius
open BiranII.NativeClusterOfficialPairStrictProduct
open BiranII.FiniteIdealSheafOpenCover
open EPI.Incidence.Coble.BlowCenter (sheaf place contract square reesIso)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPIPaperI.CobleSecondBlowupChart
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] {ι : Type w} [Fintype ι] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

open BiranII.OriginalClusterOfficialStrictTotalClass
open BiranII.OriginalFiniteTwoStageStrictExceptionPrimeIntegrality
open BiranII.OriginalFiniteSecondMarkedSmoothGeometry
open BiranII.OriginalFiniteSecondMarkedFactorialDimension
open BiranII.NativeOfficialOrdinaryMarkedExceptionalPrime
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.JointOrdinary
open CategoryTheory.Limits

open BiranII.OriginalClusterActualExceptionalPrimeRoster
open BiranII.OriginalFiniteTwoStagePicardCoordinates
open BiranII.OriginalFiniteTwoStageHyperplanePrimeNonnegative
open BiranII.OriginalFiniteTwoStageSignedPicardIntersection
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalFiniteSecondMarkedProjectivity
open TauCeti.AlgebraicGeometry.Chow

private theorem oneHotProd {α G : Type*} [Fintype α] [CommGroup G] [DecidableEq α]
    (L : α → G) (i : α) (a : ℤ) :
    (∏ j, L j ^ (if j=i then a else 0)) = L i ^ a := by
  calc
    _ = ∏ j, (if j=i then L j ^ a else 1) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j=i <;> simp [h]
    _ = _ := Fintype.prod_ite_eq' i (fun j => L j ^ a)

private theorem oneHotSum {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℤ) (i : α) :
    (∑ j, w j * (if j=i then (-1 : ℤ) else 0)) = -w i := by
  simp [mul_ite]

theorem actual_original_labelled_cluster_prime_total_coordinates
    (p : ι → k × k) (hp : Function.Injective p)
    (label : J → ι) (hLabel : Function.Injective label)
    (o : J → Cluster k) (s : J → R k)
    (a : ∀ _j : J, Fin 2 → actualReesIndex (center p))
    (e : ∀ (j : J) (i : Fin 2), Cut (center p) (a j i) (s j) ≃+*
      NativeSelectedCutRing (p (label j)) i (s j))
    (hKeep : ∀ j, MvPolynomial.eval (markCoordinate (p (label j))) (s j) ≠ 0)
    (hCoe : ∀ j i f, e j i (coefficient (center p) (a j i) (s j) f) =
      nativeSelectedCutBaseCoeff (p (label j)) i (s j) f)
    (hRatio : ∀ (j : J) (i : Fin 2), e j i (includeChart (center p) (a j i) (s j)
        (reesChartRatio (center p) (a j i) (a j i.rev))) =
      localizedDirectionCoefficient (p (label j)) i (nativeCoeff (p (label j)) i (s j))
        (EPI.Incidence.Coble.PlaneBlowup.slope (p (label j)) i)) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
    let π := originalGlobalFirstGround p
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (label r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let I₂ : Y.IdealSheafData := ⨅ r, (m r).ker
    let X := I₂.blowup
    let β := I₂.blowupToBase
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    let D (b : ι) := (originalPointX₀ (p b).1 (p b).2).ker.comap β₁
    let S (b : ι) := (I₂.blowupMap (D b).subschemeι).ker
    let F (r : J × Fin 3) := (m r).ker.comap β
    (∀ r, m r ≫ π = 𝟙 (Spec (CommRingCat.of k))) ∧
    Function.Injective (fun r : J × Fin 3 => m r (⊥ : PrimeSpectrum k)) ∧
    ∃ (hInt : IsIntegral X) (hNoeth : IsNoetherian X)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)),
      let _ : IsIntegral X := hInt
      let _ : IsNoetherian X := hNoeth
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      ∃ (hCart₁ : ∀ b, (D b).IsEffectiveCartier)
        (hCart₂ : ∀ r, (F r).IsEffectiveCartier)
        (ηS : ι → CodimensionOnePoint X)
        (ηF : (J × Fin 3) → CodimensionOnePoint X),
        let _ : DecidableEq ι := Classical.decEq ι
        let _ : DecidableEq (J × Fin 3) := Classical.decEq (J × Fin 3)
        let C := originalFiniteTwoStageSignedClass p m hCart₁ hCart₂
        (∀ b, S b = vanishingIdeal (⟨closure {(ηS b : X)},isClosed_closure⟩ : Closeds X) ∧
          primeDivisorClass (ηS b) =
            C 0 (fun i => if i=b then -1 else 0) (fun r => if label r.1=b then 1 else 0)) ∧
        (∀ r, F r = vanishingIdeal (⟨closure {(ηF r : X)},isClosed_closure⟩ : Closeds X) ∧
          primeDivisorClass (ηF r) = C 0 (fun _ => 0) (fun t => if t=r then -1 else 0)) ∧
        (∀ η : CodimensionOnePoint X, (∀ b, η ≠ ηS b) → (∀ r, η ≠ ηF r) →
          ∃ (d : ℕ) (nV : ι → ℕ) (nH : J × Fin 3 → ℕ),
            primeDivisorClass η =
              C (d : ℤ) (fun i => (nV i : ℤ)) (fun r => (nH r : ℤ))) := by
  classical
  intro Y β₁ π m I₂ X β ov D S F
  let _ : X.Over (Spec (CommRingCat.of k)) := ov
  obtain ⟨hbase,hInj,hInt,hNoeth,hFact,_hD,hS,hF,ηS,ηF,hPrimeS,hPrimeF,hTotal⟩ :=
    actual_original_labelled_cluster_exceptional_prime_roster p hp label hLabel o s a e hKeep hCoe hRatio
  let _ : IsIntegral X := hInt
  let _ : IsNoetherian X := hNoeth
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
  let _ : X.IsProjectiveOver k := actual_original_finite_second_marked_projectivity p m
  have hFD := actual_original_finite_second_marked_factorial_dimension p hp m hbase hInj
  have hdim : topologicalKrullDim X ≤ 2 := hFD.2.le
  obtain ⟨hCart₁,hCart₂,hB,hPair⟩ :=
    actual_original_finite_two_stage_picard_coordinates p hp m hbase hInj
  obtain ⟨_hi,_hn,_hf,hHpos⟩ :=
    actual_original_finite_two_stage_hyperplane_prime_nonnegative p hp m hbase hInj
  refine ⟨hbase,hInj,hInt,hNoeth,hFact,hCart₁,hCart₂,ηS,ηF,?_⟩
  intro decI decR C
  let _ : DecidableEq ι := decI
  let _ : DecidableEq (J × Fin 3) := decR
  let H : LineBundleClass X := LineBundleClass.pullback (β ≫ β₁) (originalPlaneHyperplaneClass k)
  let E (i : ι) : LineBundleClass X := LineBundleClass.pullback β (mk (hCart₁ i).toInvertibleSheaf)
  let L (r : J × Fin 3) : LineBundleClass X := mk (hCart₂ r).toInvertibleSheaf
  let SC (i : ι) : LineBundleClass X := mk (hS i).toInvertibleSheaf
  let T (i : ι) := Finset.univ.filter (fun r : J × Fin 3 => label r.1=i)
  let negV (i j : ι) : ℤ := if j=i then -1 else 0
  let negH (r t : J × Fin 3) : ℤ := if t=r then -1 else 0
  let posH (i : ι) (r : J × Fin 3) : ℤ := if label r.1=i then 1 else 0
  have hH : C 1 (fun _ => 0) (fun _ => 0) = H := by
    change H ^ (1 : ℤ) * (∏ i, E i ^ (0 : ℤ)) * (∏ r, L r ^ (0 : ℤ)) = H
    simp
  have hE (i : ι) : C 0 (negV i) (fun _ => 0) = (E i)⁻¹ := by
    change H ^ (0 : ℤ) * (∏ j, E j ^ negV i j) * (∏ r, L r ^ (0 : ℤ)) = _
    simp only [zpow_zero,Finset.prod_const_one,one_mul,mul_one]
    exact (oneHotProd E i (-1)).trans (zpow_neg_one _)
  have hL (r : J × Fin 3) : C 0 (fun _ => 0) (negH r) = (L r)⁻¹ := by
    change H ^ (0 : ℤ) * (∏ i, E i ^ (0 : ℤ)) * (∏ t, L t ^ negH r t) = _
    simp only [zpow_zero,Finset.prod_const_one,one_mul]
    exact (oneHotProd L r (-1)).trans (zpow_neg_one _)
  have hTot (i : ι) : E i = SC i * ∏ r ∈ T i, L r := hTotal i
  have hSInv (i : ι) : primeDivisorClass (ηS i) = (SC i)⁻¹ := (hPrimeS i).2
  have hFInv (r : J × Fin 3) : primeDivisorClass (ηF r) = (L r)⁻¹ := (hPrimeF r).2
  have hPosProd (i : ι) : (∏ r, L r ^ posH i r) = ∏ r ∈ T i, L r := by
    rw [show T i = Finset.univ.filter (fun r : J × Fin 3 => label r.1=i) from rfl,Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro r _
    by_cases h : label r.1=i <;> simp [posH,h]
  have hStrict (i : ι) : primeDivisorClass (ηS i) = C 0 (negV i) (posH i) := by
    symm
    change H ^ (0 : ℤ) * (∏ j, E j ^ negV i j) * (∏ r, L r ^ posH i r) = _
    rw [hSInv i,hPosProd i,zpow_zero,one_mul]
    have he : (∏ j, E j ^ negV i j) = (E i)⁻¹ :=
      (oneHotProd E i (-1)).trans (zpow_neg_one _)
    rw [he,hTot i,mul_inv_rev]
    calc
      _ = (SC i)⁻¹ * ((∏ r ∈ T i, L r)⁻¹ * ∏ r ∈ T i, L r) := by ac_rfl
      _ = _ := by simp
  have hNear (r : J × Fin 3) : primeDivisorClass (ηF r) = C 0 (fun _ => 0) (negH r) :=
    (hFInv r).trans (hL r).symm
  refine ⟨fun i => ⟨(hPrimeS i).1,hStrict i⟩,fun r => ⟨(hPrimeF r).1,hNear r⟩,?_⟩
  intro η hNeS hNeF
  let P := classIntersectionNumber k X
  have hPair' (a a' : ℤ) (u u' : ι → ℤ) (v v' : J × Fin 3 → ℤ) :
      P (C a u v) (C a' u' v') =
        a*a' - (∑ i, u i*u' i) - ∑ r, v r*v' r :=
    hPair a a' u u' v v'
  obtain ⟨⟨d,nV,nH⟩,hη⟩ := hB.2 (primeDivisorClass η)
  change C d nV nH = primeDivisorClass η at hη
  have hd : 0 ≤ d := by
    have h := hPair' d 1 nV (fun _ => 0) nH (fun _ => 0)
    rw [hη,hH] at h
    have h' : P (primeDivisorClass η) H = d := by simpa using h
    rw [← h']
    exact hHpos η
  have hV (i : ι) : 0 ≤ nV i := by
    have hProd (U : Finset (J × Fin 3)) :
        0 ≤ P (primeDivisorClass η) (∏ r ∈ U, primeDivisorClass (ηF r)) := by
      induction U using Finset.induction_on with
      | empty =>
        change 0 ≤ classIntersectionNumber k X (primeDivisorClass η)
          (∏ r ∈ (∅ : Finset (J × Fin 3)), primeDivisorClass (ηF r))
        simp
      | @insert r U hr ih =>
        rw [Finset.prod_insert hr,show P = classIntersectionNumber k X from rfl,
          classIntersectionNumber_mul_right k hdim]
        exact add_nonneg
          (classIntersectionNumber_primeDivisorClass_nonneg_of_ne k hdim (hNeF r)) ih
    have hInv (U : Finset (J × Fin 3)) :
        (∏ r ∈ U, L r)⁻¹ = ∏ r ∈ U, primeDivisorClass (ηF r) := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl (fun r _ => (hFInv r).symm)
    have hEprime : (E i)⁻¹ = primeDivisorClass (ηS i) * ∏ r ∈ T i, primeDivisorClass (ηF r) := by
      rw [hTot i,mul_inv_rev,hInv,hSInv]
      exact mul_comm _ _
    have hPos : 0 ≤ P (primeDivisorClass η) (E i)⁻¹ := by
      rw [hEprime,show P = classIntersectionNumber k X from rfl,
        classIntersectionNumber_mul_right k hdim]
      exact add_nonneg (classIntersectionNumber_primeDivisorClass_nonneg_of_ne k hdim (hNeS i))
        (hProd (T i))
    have h := hPair' d 0 nV (negV i) nH (fun _ => 0)
    rw [hη,hE i] at h
    have hSum : (∑ j, nV j*negV i j) = -nV i := oneHotSum nV i
    rw [hSum] at h
    have he : P (primeDivisorClass η) (E i)⁻¹ = nV i := by simpa using h
    rw [← he]
    exact hPos
  have hHn (r : J × Fin 3) : 0 ≤ nH r := by
    have h := hPair' d 0 nV (fun _ => 0) nH (negH r)
    rw [hη,← hNear r] at h
    have hSum : (∑ t, nH t*negH r t) = -nH r := oneHotSum nH r
    rw [hSum] at h
    have he : P (primeDivisorClass η) (primeDivisorClass (ηF r)) = nH r := by simpa using h
    rw [← he]
    exact classIntersectionNumber_primeDivisorClass_nonneg_of_ne k hdim (hNeF r)
  refine ⟨d.toNat,fun i => (nV i).toNat,fun r => (nH r).toNat,?_⟩
  have hd' : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
  have hV' : (fun i => ((nV i).toNat : ℤ)) = nV := funext (fun i => Int.toNat_of_nonneg (hV i))
  have hH' : (fun r => ((nH r).toNat : ℤ)) = nH := funext (fun r => Int.toNat_of_nonneg (hHn r))
  rw [hd',hV',hH']
  exact hη.symm

end
end BiranII.OriginalLabelledClusterPrimeTotalCoordinates
