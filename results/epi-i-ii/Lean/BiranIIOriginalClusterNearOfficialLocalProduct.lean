import BiranIIOriginalClusterActualNearOwnPrincipalCentre
import BiranIIOriginalClusterNearRefinedRadius
import BiranIINativeClusterOfficialOwnPairProduct
import BiranIIFiniteIdealSheafOpenCover
import EPIPaperICriticalOriginalProjectivePlaneProper

/-! Actual original cluster, same first surface, labelled near rays
and selected pivot. The entire official second blowup over the
actual isolated chosen mark satisfies the exact proper-transform
product with this one marked exceptional divisor; every other
near exceptional divisor is absent on this preimage. -/
namespace BiranII.OriginalClusterNearOfficialLocalProduct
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
open BiranII.NativeClusterOfficialPairStrictProduct BiranII.NativeClusterOfficialOwnPairProduct
open BiranII.FiniteIdealSheafOpenCover
open EPI.Incidence.Coble.BlowCenter (sheaf place contract square reesIso)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPIPaperI.CobleSecondBlowupChart
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_cluster_near_official_local_product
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
    (b : J × Fin 3) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (label r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let I : Y.IdealSheafData := ⨅ r, (m r).ker
    let i := originalNearPivot (originalClusterRayRoster (o b.1) b.2)
    let t := originalNearSlope (originalClusterRayRoster (o b.1) b.2)
    let A := NativeSelectedCutRing (p (label b.1)) i (s b.1)
    let c₀ := localizedDirectionCoefficient (p (label b.1)) i (nativeCoeff (p (label b.1)) i (s b.1))
    let v := originalGlobalSelectedDirectionPivot p (label b.1) i (s b.1) (a b.1 i) (e b.1 i)
    let ρ := localizedDirectionEval (p (label b.1)) i (nativeCoeff (p (label b.1)) i (s b.1)) t
      (actual_direction_base_separator_nonzero (p (label b.1)) i (s b.1) (hKeep b.1) t)
    ∃ (d : A) (hd : ρ d ≠ 0),
      let B := Localization.Away d
      let c : A →+* B := algebraMap A B
      let j := Spec.map (CommRingCat.ofHom c)
      let w := j ≫ v
      let ρ' : B →+* k := IsLocalization.Away.lift (S := B) (g := ρ) d
        (isUnit_iff_ne_zero.mpr hd)
      let r : B := c (c₀ (radial (p (label b.1)) i))
      let g : B := c (c₀ (nativeNearSlopeShift (p (label b.1)) i t))
      ∃ hPair : sheaf (seamPairIdeal g r) = I.comap w,
        let q := place (seamPairIdeal g r) I w hPair
        let β := I.blowupToBase
        let D := (originalPointX₀ (p (label b.1)).1 (p (label b.1)).2).ker.comap
          (originalFiniteProjectiveCenter p).blowupToBase
        let S := (I.blowupMap D.subschemeι).ker
        IsOpenImmersion w ∧
        Spec.map (CommRingCat.ofHom ρ') ≫ w = m b ∧
        IsOpenImmersion q ∧ Set.range q = β ⁻¹' Set.range w ∧
        (D.comap β).comap q = (S * (m b).ker.comap β).comap q ∧
        (∀ x : J × Fin 3, x ≠ b → ((m x).ker.comap β).comap q = ⊤) := by
  classical
  intro Y m I i t A c₀ v ρ
  obtain ⟨d,hd,hOpen,hMark,hForeign,hCentre⟩ :=
    actual_original_cluster_near_own_principal_centre p hp label hLabel o s a e
      hKeep hCoe hRatio b
  let B := Localization.Away d
  let c : A →+* B := algebraMap A B
  let w := Spec.map (CommRingCat.ofHom c) ≫ v
  let r : B := c (c₀ (radial (p (label b.1)) i))
  let g : B := c (c₀ (nativeNearSlopeShift (p (label b.1)) i t))
  let D := (originalPointX₀ (p (label b.1)).1 (p (label b.1)).2).ker.comap
    (originalFiniteProjectiveCenter p).blowupToBase
  have hPair : sheaf (seamPairIdeal g r) = I.comap w :=
    (congrArg (fun L : Ideal B => sheaf L) (seamPairIdeal_symm g r)).trans hCentre.symm
  let _ : IsOpenImmersion w := hOpen
  have hD : D.comap w = principal r :=
    actual_original_near_refined_radius_ideal p (label b.1) i (s b.1)
      (a b.1 i) (e b.1 i) (hCoe b.1 i) d
  have hReg := actual_original_near_refined_radius_regular
    (p (label b.1)) i (s b.1) t (hKeep b.1) d hd
  let _ : IsDomain B := hReg.1
  let πP := Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)
  let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
  let _ : IsProper πP := original_projective_plane_to_coefficient_isProper k
  let _ : IsLocallyNoetherian (originalPlane k) := LocallyOfFiniteType.isLocallyNoetherian πP
  let _ : IsProper β₁ := (originalFiniteProjectiveCenter p).isProper_blowupToBase_of_isLocallyNoetherian
  let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian β₁
  have hProd := actual_native_cluster_official_own_pair_product
    (fun x : J × Fin 3 => (m x).ker) D b w r g
    hReg.2.1 hReg.2.2.1 hReg.2.2.2.2.2 hPair hD hForeign
  exact ⟨d,hd,hPair,hOpen,hMark,hProd.1,hProd.2.1,hProd.2.2.1,hProd.2.2.2⟩

end
end BiranII.OriginalClusterNearOfficialLocalProduct
