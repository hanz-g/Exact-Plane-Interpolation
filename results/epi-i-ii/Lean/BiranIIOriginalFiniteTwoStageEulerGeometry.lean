import BiranIIOriginalOrdinarySingletonGlobalFrame
import BiranIIOriginalMovingDirectionGlobalFirstSmooth
import BiranIINativeStandardProjectivePlaneIntegral
import EPIPaperIOriginalLabelledPointDisjointness
import EPIActualNativeFrameTransport
import BiranIISecondCenterDisjointIdealBaseChange
import TauCeti.AlgebraicGeometry.Blowup.Modification

/-! Exact original proper plane and first marked blowup geometry, and an
actual point away from each finite rational roster. No cohomology or
Euler elaboration is imported here. -/
namespace BiranII.OriginalFiniteTwoStageEulerGeometry
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules Scheme.IdealSheafData
open EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.CriticalOriginalProjectivePlaneProper EPIPaperI.OriginalLabelledPointDisjointness
open EPI.Incidence.Coble.ProperBridge EPI.ActualNativeFrameTransport
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.SecondCenterDisjointIdealBaseChange
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalFirstSmooth
open BiranII.OriginalOrdinarySingletonOffCenter BiranII.OriginalOrdinarySingletonGlobalFrame
open BiranII.NativeStandardProjectivePlaneIntegral
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_nonempty_off_finite_roster
    {Y : Scheme.{u}} {ν : Type z} [Fintype ν]
    (m : ν → (Spec (CommRingCat.of k) ⟶ Y))
    (hClosed : ∀ i, IsClosedImmersion (m i))
    (hDistinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (z : k → Y) (hz : Function.Injective z) :
    (((⨅ i, (m i).ker : Y.IdealSheafData).support.compl) : Set ↥Y).Nonempty := by
  classical
  let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  let _ : ∀ i, IsClosedImmersion (m i) := hClosed
  let _ : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let _ : ∀ i, QuasiCompact (m i) := fun i => by
    constructor
    intro U _ _
    exact (Set.toFinite ((m i) ⁻¹' U : Set (PrimeSpectrum k))).isCompact
  have hSupport (i : ν) : ((m i).ker.support : Set ↥Y) = Set.range (m i) := by
    rw [Scheme.Hom.support_ker,(m i).isClosedEmbedding.isClosed_range.closure_eq]
  have hDisj : Pairwise (fun i j => Disjoint ((m i).ker.support : Set ↥Y)
      ((m j).ker.support : Set ↥Y)) := by
    intro i j hij
    rw [hSupport i,hSupport j]
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,h⟩
    have ha : a = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
    have hb : b = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
    exact hij (hDistinct (by simpa only [ha,hb] using h.symm))
  let I : Y.IdealSheafData := ⨅ i, (m i).ker
  have hI : I = ∏ i, (m i).ker :=
    disjoint_supported_ideal_iInf_eq_product (fun i => (m i).ker) hDisj
  have hSupp : (I.support : Set ↥Y) = ⋃ i, Set.range (m i) := by
    rw [hI,coe_support_prod]
    simp only [hSupport]
  let bad (i : ν) := if h : ∃ t, z t = m i (⊥ : PrimeSpectrum k) then Classical.choose h else 0
  obtain ⟨t,ht⟩ := (Set.finite_range bad).exists_notMem
  refine ⟨z t,?_⟩
  change z t ∉ I.support
  intro htI
  have htU : z t ∈ ⋃ i, Set.range (m i) :=
    (congrArg (fun S : Set ↥Y => z t ∈ S) hSupp).mp htI
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp htU
  obtain ⟨y,hy⟩ := hi
  have hyt : z t = m i (⊥ : PrimeSpectrum k) :=
    hy.symm.trans (congrArg (m i) (Subsingleton.elim y (⊥ : PrimeSpectrum k)))
  have hEx : ∃ u, z u = m i (⊥ : PrimeSpectrum k) := ⟨t,hyt⟩
  have hb : t = bad i := by
    unfold bad
    rw [dite_eq_left hEx]
    exact hz (hyt.trans (Classical.choose_spec hEx).symm)
  exact ht ⟨i,hb.symm⟩


theorem actual_original_finite_first_off_nonempty
    (p : ι → k × k) (hp : Function.Injective p) :
    ((originalFiniteProjectiveCenter p).support.compl : Set ↥(originalPlane k)).Nonempty := by
  classical
  let m₁ (j : ι) := originalPointX₀ (p j).1 (p j).2
  have hClosed₁ (j : ι) : IsClosedImmersion (m₁ j) :=
    originalPointX₀_isClosedImmersion (p j).1 (p j).2
  have hDistinct₁ : Function.Injective (fun j : ι => m₁ j (⊥ : PrimeSpectrum k)) := by
    intro i j h
    exact hp (original_point_eq_forces_coordinates (p i).1 (p i).2 (p j).1 (p j).2
      (⊥ : PrimeSpectrum k) (⊥ : PrimeSpectrum k) h)
  let z₁ (t : k) := originalPointX₀ (0 : k) t (⊥ : PrimeSpectrum k)
  have hz₁ : Function.Injective z₁ := by
    intro a b h
    exact congrArg Prod.snd (original_point_eq_forces_coordinates (0 : k) a 0 b
      (⊥ : PrimeSpectrum k) (⊥ : PrimeSpectrum k) h)
  exact actual_nonempty_off_finite_roster m₁ hClosed₁ hDistinct₁ z₁ hz₁


theorem actual_original_finite_first_geometry
    (p : ι → k × k) (hp : Function.Injective p) :
    IsIntegral (originalFiniteProjectiveCenter p).blowup ∧
      IsProper (originalGlobalFirstGround p) ∧
      SmoothOfRelativeDimension 2 (originalGlobalFirstGround p) := by
  let I : (originalPlane k).IdealSheafData := originalFiniteProjectiveCenter p
  let β := I.blowupToBase
  let π := Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)
  let _ : IsIntegral (originalPlane k) := actual_native_coordinate_projective_space_integral (0 : Fin 3)
  let _ : SmoothOfRelativeDimension 2 π := smooth_space k 2
  let _ : IsProper π := original_projective_plane_to_coefficient_isProper k
  have hNe : (I.support.compl : Set ↥(originalPlane k)).Nonempty :=
    actual_original_finite_first_off_nonempty p hp
  have hSupp : I.support ≠ ⊤ := by
    intro h
    obtain ⟨y,hy⟩ := hNe
    have hy' : y ∉ I.support := hy
    apply hy'
    exact (congrArg (fun S : TopologicalSpace.Closeds (originalPlane k) => y ∈ S) h).mpr
      (show y ∈ (⊤ : TopologicalSpace.Closeds (originalPlane k)) from Set.mem_univ y)
  have hInt : IsIntegral I.blowup := Scheme.IdealSheafData.isIntegral_blowup (I := I) hSupp
  let _ : IsLocallyNoetherian (originalPlane k) := LocallyOfFiniteType.isLocallyNoetherian π
  let _ : IsProper β := I.isProper_blowupToBase_of_isLocallyNoetherian
  have hProper : IsProper (β ≫ π) := inferInstance
  exact ⟨hInt,hProper,actual_original_finite_projective_first_blowup_smooth p hp⟩


theorem actual_original_finite_second_off_nonempty
    (p : ι → k × k) (hp : Function.Injective p)
    {ρ : Type z} [Fintype ρ]
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    (((⨅ b, (q b).ker : (originalFiniteProjectiveCenter p).blowup.IdealSheafData).support.compl) :
      Set ↥((originalFiniteProjectiveCenter p).blowup)).Nonempty := by
  classical
  let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  let _ : IsProper (originalGlobalFirstGround p) := (actual_original_finite_first_geometry p hp).2.1
  obtain ⟨a,_ha,hs⟩ := actual_original_ordinary_singleton_separator p
  obtain ⟨v,_hOpen,_hPB,hv⟩ := actual_original_ordinary_singleton_off_center_lift p hp a
  obtain ⟨_hGeom,hInj⟩ := actual_original_ordinary_singleton_mark_geometry p a hs v hv
  have hClosed (b : ρ) : IsClosedImmersion (q b) :=
    isClosedImmersion_of_comp_eq_id (originalGlobalFirstGround p) (q b) (hq b)
  exact actual_nonempty_off_finite_roster q hClosed hDistinct
    (fun t => originalOrdinarySingletonMark p a hs v t (⊥ : PrimeSpectrum k)) hInj

end
end BiranII.OriginalFiniteTwoStageEulerGeometry
