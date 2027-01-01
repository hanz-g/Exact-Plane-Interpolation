import BiranIIOriginalClusterNativeNearJetReadback
import EPIPaperIOriginalLabelledPointDisjointness
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-! On the original first blown-up plane, actual near mark b lies on
the proper exceptional divisor with its own original label and is
disjoint from each foreign proper exceptional support. This is
literal kernel inclusion/disjointness, not a numerical incidence. -/
namespace BiranII.OriginalClusterProperExceptionalIncidence
open EPIPaperI.OriginalLabelledPointDisjointness
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open EPIOneMarkedRees EPIOneMarkedRees.Overlap.Fractions BiranII EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Quartet EPI.Quartet.Cluster
open EPI.Incidence.Coble.PlaneBlowup
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionDistinctNearRoster
open BiranII.OriginalClusterNearStrictRows
open BiranII.OriginalClusterNativeNearJetReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι] {J : Type z}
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


theorem actual_original_cluster_proper_exceptional_incidence
    (p : ι → k × k) (hp : Function.Injective p)
    (label : J → ι)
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
    let D := (originalPointX₀ (p j).1 (p j).2).ker.comap
      (originalFiniteProjectiveCenter p).blowupToBase
    (∀ b : J × Fin 3, label b.1 = j → D ≤ (m b).ker) ∧
    (∀ b : J × Fin 3, label b.1 ≠ j →
      Disjoint ((m b).ker.support : Set Y) (D.support : Set Y)) := by
  intro Y m D
  let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
  let P (b : ι) := originalPointX₀ (p b).1 (p b).2
  let K (b : J × Fin 3) := (m b).ker
  have hB (b : J × Fin 3) :
      IsClosedImmersion (m b) ∧ m b ≫ β₁ = P (label b.1) :=
    (actual_original_cluster_native_ray_roster p (label b.1) (s b.1) (a b.1) (e b.1)
      (hKeep b.1) (hCoe b.1) (hRatio b.1) (o b.1)).1 b.2
  have hSupp (b : J × Fin 3) : ((K b).support : Set Y) = Set.range (m b) :=
    closed_field_support_range (m b) (hB b).1
  have hSuppP (b : ι) : ((P b).ker.support : Set (originalPlane k)) = Set.range (P b) :=
    closed_field_support_range (P b) (originalPointX₀_isClosedImmersion (p b).1 (p b).2)
  have hOwn (b : J × Fin 3) (hb : label b.1 = j) : D ≤ K b := by
    have hbOver : m b ≫ β₁ = P j := (hB b).2.trans (congrArg P hb)
    apply (le_ker_iff_comap_eq_bot D (m b)).mpr
    change (((P j).ker.comap β₁).comap (m b)) = ⊥
    exact (comap_comp (P j).ker (m b) β₁).symm.trans
      ((congrArg (fun z => (P j).ker.comap z) hbOver).trans (Scheme.Hom.comap_ker_self (P j)))
  have hOther (b : J × Fin 3) (hb : label b.1 ≠ j) :
      Disjoint ((K b).support : Set Y) (D.support : Set Y) := by
    apply Set.disjoint_left.mpr
    intro y hy hyD
    obtain ⟨z,hz⟩ := (congrArg (fun A : Set Y => y ∈ A) (hSupp b)).mp hy
    have hP : β₁ y ∈ ((P j).ker.support : Set (originalPlane k)) := by
      change y ∈ (((P j).ker.comap β₁).support : Set Y) at hyD
      rw [support_comap] at hyD
      exact hyD
    obtain ⟨x,hx⟩ := (congrArg (fun A : Set (originalPlane k) => β₁ y ∈ A) (hSuppP j)).mp hP
    have hRead : β₁ (m b z) = P (label b.1) z :=
      (Scheme.Hom.comp_apply _ _ _).symm.trans
        (congrArg (fun f : Spec (CommRingCat.of k) ⟶ originalPlane k => f z) (hB b).2)
    have he : P (label b.1) z = P j x :=
      hRead.symm.trans ((congrArg β₁ hz).trans hx.symm)
    have hCoord : p (label b.1) = p j :=
      original_point_eq_forces_coordinates _ _ _ _ z x he
    exact hb (hp hCoord)
  exact ⟨hOwn,hOther⟩

end
end BiranII.OriginalClusterProperExceptionalIncidence
