import BiranIIOriginalClusterNearOfficialLocalProduct
import BiranIINativeMarkedStrictProductGluing
import EPIPaperIOriginalLabelledPointDisjointness
import BiranIIOriginalClusterProperExceptionalIncidence

/-! Original finite two-stage blown-up projective plane, unchanged
cluster rays and first selected chart data. The total transform of
each original proper exceptional divisor is exactly its true
strict transform plus its own second exceptional divisors. In
ideal-sheaf language the sum is the following equality of actual
products, including the labels with no near cluster. -/
namespace BiranII.OriginalClusterOfficialStrictTotalGlobal
open BiranII.OriginalClusterNearOfficialLocalProduct BiranII.OriginalClusterProperExceptionalIncidence
open BiranII.NativeMarkedStrictProductGluing
open EPIPaperI.OriginalLabelledPointDisjointness
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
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
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem closed_field_support_range {Y : Scheme.{u}}
    (f : Spec (CommRingCat.of k) ⟶ Y) (h : IsClosedImmersion f) :
    (f.ker.support : Set Y) = Set.range f := by
  let _ : IsClosedImmersion f := h
  let _ : QuasiCompact f := by
    constructor
    intro U _ _
    exact (Set.toFinite (f ⁻¹' U : Set (PrimeSpectrum k))).isCompact
  rw [Scheme.Hom.support_ker,f.isClosedEmbedding.isClosed_range.closure_eq]

theorem actual_original_cluster_official_strict_total_global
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
        (EPI.Incidence.Coble.PlaneBlowup.slope (p (label j)) i))
    (j : ι) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (label r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let I : Y.IdealSheafData := ⨅ r, (m r).ker
    let β := I.blowupToBase
    let D := (originalPointX₀ (p j).1 (p j).2).ker.comap
      (originalFiniteProjectiveCenter p).blowupToBase
    let _ : DecidableEq ι := Classical.decEq ι
    let T := Finset.univ.filter (fun b : J × Fin 3 => label b.1 = j)
    D.comap β = (I.blowupMap D.subschemeι).ker *
      (∏ b ∈ T, (m b).ker.comap β) := by
  classical
  intro Y m I β D dec T
  let _ : DecidableEq ι := dec
  let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
  let πP := Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)
  let _ : IsProper πP := original_projective_plane_to_coefficient_isProper k
  let _ : IsLocallyNoetherian (originalPlane k) := LocallyOfFiniteType.isLocallyNoetherian πP
  let _ : IsProper β₁ := (originalFiniteProjectiveCenter p).isProper_blowupToBase_of_isLocallyNoetherian
  let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian β₁
  let P (b : ι) := originalPointX₀ (p b).1 (p b).2
  let K (b : J × Fin 3) := (m b).ker
  have hT (b : J × Fin 3) : b ∈ T ↔ label b.1 = j := by
    change b ∈ Finset.univ.filter (fun b : J × Fin 3 => label b.1 = j) ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have hInc := actual_original_cluster_proper_exceptional_incidence p hp label o s a e
    hKeep hCoe hRatio j
  have hSupp (b : J × Fin 3) : ((K b).support : Set Y) = Set.range (m b) := by
    have hClosed : IsClosedImmersion (m b) :=
      (((actual_original_cluster_native_ray_roster p (label b.1) (s b.1) (a b.1) (e b.1)
        (hKeep b.1) (hCoe b.1) (hRatio b.1) (o b.1)).1 b.2).1)
    exact closed_field_support_range (m b) hClosed
  have hOwn (b : J × Fin 3) (hb : b ∈ T) : D ≤ K b :=
    hInc.1 b ((hT b).mp hb)
  have hOther (b : J × Fin 3) (hb : b ∉ T) :
      Disjoint ((K b).support : Set Y) (D.support : Set Y) :=
    hInc.2 b (fun h => hb ((hT b).mpr h))
  have hLocal (b : J × Fin 3) (hb : b ∈ T) :
      ∃ (Z : Scheme.{u}) (f : Z ⟶ I.blowup),
        IsOpenImmersion f ∧
        (∀ x : I.blowup, β x ∈ ((K b).support : Set Y) → x ∈ Set.range f) ∧
        (D.comap β).comap f = (((I.blowupMap D.subschemeι).ker)*(K b).comap β).comap f ∧
        (∀ a, a ≠ b → ((K a).comap β).comap f = ⊤) := by
    let i := originalNearPivot (originalClusterRayRoster (o b.1) b.2)
    let t := originalNearSlope (originalClusterRayRoster (o b.1) b.2)
    let A := NativeSelectedCutRing (p (label b.1)) i (s b.1)
    let c₀ := localizedDirectionCoefficient (p (label b.1)) i (nativeCoeff (p (label b.1)) i (s b.1))
    let v := originalGlobalSelectedDirectionPivot p (label b.1) i (s b.1) (a b.1 i) (e b.1 i)
    let ρ := localizedDirectionEval (p (label b.1)) i (nativeCoeff (p (label b.1)) i (s b.1)) t
      (actual_direction_base_separator_nonzero (p (label b.1)) i (s b.1) (hKeep b.1) t)
    obtain ⟨d,hd,hPair,_hOpen,hMark,hQ,hRange,hProd,hOtherNear⟩ :=
      actual_original_cluster_near_official_local_product p hp label hLabel o s a e
        hKeep hCoe hRatio b
    let B := Localization.Away d
    let c : A →+* B := algebraMap A B
    let w := Spec.map (CommRingCat.ofHom c) ≫ v
    let ρ' : B →+* k := IsLocalization.Away.lift (S := B) (g := ρ) d
      (isUnit_iff_ne_zero.mpr hd)
    let r : B := c (c₀ (radial (p (label b.1)) i))
    let g : B := c (c₀ (nativeNearSlopeShift (p (label b.1)) i t))
    let q := place (seamPairIdeal g r) I w hPair
    let Db := (P (label b.1)).ker.comap β₁
    have hEqD : D = Db := congrArg (fun x : ι => (P x).ker.comap β₁) ((hT b).mp hb).symm
    have hFinal : (D.comap β).comap q =
        (((I.blowupMap D.subschemeι).ker)*(K b).comap β).comap q := by
      exact (congrArg (fun L : Y.IdealSheafData => (L.comap β).comap q =
        (((I.blowupMap L.subschemeι).ker)*(K b).comap β).comap q) hEqD).mpr hProd
    have hCov (x : I.blowup) (hx : β x ∈ ((K b).support : Set Y)) :
        x ∈ Set.range q := by
      have hR : Set.range q = β ⁻¹' Set.range w := hRange
      rw [hR]
      obtain ⟨z,hz⟩ := (congrArg (fun A : Set Y => β x ∈ A) (hSupp b)).mp hx
      have hVal : w (Spec.map (CommRingCat.ofHom ρ') z) = m b z :=
        (Scheme.Hom.comp_apply _ _ _).symm.trans
          (congrArg (fun f : Spec (CommRingCat.of k) ⟶ Y => f z) hMark)
      exact ⟨Spec.map (CommRingCat.ofHom ρ') z,hVal.trans hz⟩
    exact ⟨_,q,hQ,hCov,hFinal,hOtherNear⟩
  exact actual_marked_strict_product_glue K D T hOwn hOther hLocal

end
end BiranII.OriginalClusterOfficialStrictTotalGlobal
