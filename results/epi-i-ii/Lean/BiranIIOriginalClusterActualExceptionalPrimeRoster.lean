import BiranIIOriginalClusterOfficialStrictTotalClass
import BiranIIOriginalFiniteTwoStageStrictExceptionPrimeIntegrality
import BiranIIOriginalFiniteSecondMarkedSmoothGeometry
import BiranIIOriginalFiniteSecondMarkedFactorialDimension
import BiranIINativeOfficialOrdinaryMarkedExceptionalPrime
import TauCeti.AlgebraicGeometry.CartierDivisor.Excision

/-! On the same selected original marked clustered surface, allowing any retained subset of the original near centers, every strict first
exceptional curve and every second exceptional curve is an actual prime
divisor, with its actual ideal class. This is the precise native bridge
needed to use the ordinary prime-intersection nonnegativity in the nef
test, including original ordinary labels with no near points. -/
namespace BiranII.OriginalClusterActualExceptionalPrimeRoster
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

theorem actual_original_labelled_cluster_exceptional_prime_roster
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
    let π := originalGlobalFirstGround p
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (label r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let I₂ : Y.IdealSheafData := ⨅ r, (m r).ker
    let X := I₂.blowup
    let β := I₂.blowupToBase
    let D (b : ι) := (originalPointX₀ (p b).1 (p b).2).ker.comap
      (originalFiniteProjectiveCenter p).blowupToBase
    let S (b : ι) := (I₂.blowupMap (D b).subschemeι).ker
    let F (r : J × Fin 3) := (m r).ker.comap β
    (∀ r, m r ≫ π = 𝟙 (Spec (CommRingCat.of k))) ∧
    Function.Injective (fun r : J × Fin 3 => m r (⊥ : PrimeSpectrum k)) ∧
    ∃ (hInt : IsIntegral X) (hNoeth : IsNoetherian X)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)),
      let _ : IsIntegral X := hInt
      let _ : IsNoetherian X := hNoeth
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      ∃ (hD : ∀ b, (D b).IsEffectiveCartier)
        (hS : ∀ b, (S b).IsEffectiveCartier)
        (hF : ∀ r, (F r).IsEffectiveCartier)
        (ηS : ι → CodimensionOnePoint X)
        (ηF : (J × Fin 3) → CodimensionOnePoint X),
        (∀ b, S b = vanishingIdeal (⟨closure {(ηS b : X)},isClosed_closure⟩ : Closeds X) ∧
          primeDivisorClass (ηS b) = (mk (hS b).toInvertibleSheaf)⁻¹) ∧
        (∀ r, F r = vanishingIdeal (⟨closure {(ηF r : X)},isClosed_closure⟩ : Closeds X) ∧
          primeDivisorClass (ηF r) = (mk (hF r).toInvertibleSheaf)⁻¹) ∧
        let _ : DecidableEq ι := Classical.decEq ι
        ∀ b, LineBundleClass.pullback β (mk (hD b).toInvertibleSheaf) =
          mk (hS b).toInvertibleSheaf *
            ∏ r ∈ Finset.univ.filter (fun r : J × Fin 3 => label r.1 = b),
              mk (hF r).toInvertibleSheaf := by
  classical
  intro Y π m I₂ X β D S F
  let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
  let q (j : J) (i : Fin 3) := m (j,i)
  have hR (j : J) :
      (∀ i : Fin 3, IsClosedImmersion (q j i) ∧ q j i ≫ β₁ =
        originalPointX₀ (p (label j)).1 (p (label j)).2) ∧
      Function.Injective (fun i : Fin 3 => q j i (⊥ : PrimeSpectrum k)) :=
    actual_original_cluster_native_ray_roster p (label j) (s j) (a j) (e j)
      (hKeep j) (hCoe j) (hRatio j) (o j)
  have hOver (j : J) (i : Fin 3) := ((hR j).1 i).2
  have hWithin (j : J) := (hR j).2
  have hInj : Function.Injective (fun r : J × Fin 3 => m r (⊥ : PrimeSpectrum k)) :=
    actual_original_global_near_roster_injective p hp label hLabel
      q hOver hWithin
  have hbase (r : J × Fin 3) : m r ≫ π = 𝟙 (Spec (CommRingCat.of k)) := by
    let πP := Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)
    change m r ≫ β₁ ≫ πP = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ πP) (hOver r.1 r.2)).trans
        (originalPointX₀_over_coefficients (p (label r.1)).1 (p (label r.1)).2))
  have hGeom := actual_original_finite_second_marked_smooth_geometry p hp m hbase hInj
  let π₂ : X ⟶ Spec (CommRingCat.of k) := β ≫ π
  have hInt : IsIntegral X := hGeom.1
  let _ : IsIntegral X := hInt
  let _ : IsProper π₂ := hGeom.2.1
  have hNoeth : IsNoetherian X := isNoetherian_of_finiteType π₂
  let _ : IsNoetherian X := hNoeth
  have hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) :=
    (actual_original_finite_second_marked_factorial_dimension p hp m hbase hInj).1
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
  refine ⟨hbase,hInj,hInt,hNoeth,hFact,?_⟩
  obtain ⟨hD,hS,hF,hClass⟩ :=
    actual_original_cluster_official_strict_total_class p hp label hLabel o s a e hKeep hCoe hRatio
  have hPrime (K : X.IdealSheafData) (hK : K.IsEffectiveCartier) (hIntK : IsIntegral K.subscheme) :
      ∃ η : CodimensionOnePoint X,
        K = vanishingIdeal (⟨closure {(η : X)},isClosed_closure⟩ : Closeds X) ∧
        primeDivisorClass η = (mk hK.toInvertibleSheaf)⁻¹ := by
    let _ : IsIntegral K.subscheme := hIntK
    let η : CodimensionOnePoint X :=
      ⟨K.subschemeι (genericPoint K.subscheme),hK.coheight_subschemeι_genericPoint⟩
    have hIdeal : K = vanishingIdeal (⟨closure {(η : X)},isClosed_closure⟩ : Closeds X) :=
      K.vanishingIdeal_closure_subschemeι_genericPoint.symm
    refine ⟨η,hIdeal,?_⟩
    rw [primeDivisorClass_def]
    exact congrArg Inv.inv (mk_toInvertibleSheaf_congr _ hK hIdeal.symm)
  have hEachS (b : ι) :
      ∃ η : CodimensionOnePoint X,
        S b = vanishingIdeal (⟨closure {(η : X)},isClosed_closure⟩ : Closeds X) ∧
        primeDivisorClass η = (mk (hS b).toInvertibleSheaf)⁻¹ := by
    have h := actual_original_finite_two_stage_strict_exception_integrality p hp m hbase hInj b
    obtain ⟨_hCart,_hInt,_hOff,hIntS,_hIso⟩ := h
    exact hPrime (S b) (hS b) hIntS
  have hFirst := actual_original_finite_first_geometry p hp
  let _ : IsProper π := hFirst.2.1
  let _ : IsSeparated π := inferInstance
  let _ : SmoothOfRelativeDimension 2 π := hFirst.2.2
  have hEachF (r : J × Fin 3) :
      ∃ η : CodimensionOnePoint X,
        F r = vanishingIdeal (⟨closure {(η : X)},isClosed_closure⟩ : Closeds X) ∧
        primeDivisorClass η = (mk (hF r).toInvertibleSheaf)⁻¹ := by
    obtain ⟨_A,_alg,_v,_ρ,_hOpen,_hρ,_eQ,_eS,_hComp,_he,_e,_hPB,_hCart,hIntF,_η,_hIdeal,_hSupport⟩ :=
      actual_native_official_ordinary_marked_exceptional_prime π m hbase hInj r
    exact hPrime (F r) (hF r) hIntF
  choose ηS hIdealS hPrimeS using hEachS
  choose ηF hIdealF hPrimeF using hEachF
  exact ⟨hD,hS,hF,ηS,ηF,fun b => ⟨hIdealS b,hPrimeS b⟩,
    fun r => ⟨hIdealF r,hPrimeF r⟩,hClass⟩

end
end BiranII.OriginalClusterActualExceptionalPrimeRoster
