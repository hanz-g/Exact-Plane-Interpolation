import BiranIINativeClusterNearOwnPrincipalCentre
import BiranIINativeOriginalClusterNearKernelPair
import BiranIIOriginalClusterNativeNearJetReadback
import BiranIIOriginalMovingDirectionGlobalNearDisjointness

/-! The genuine second centre on the actual first blowup, isolated
at one of the unchanged original labelled near rays. On an actual
principal refinement of its same selected pivot, the whole second
centre is exactly the extension of the actual radius/translated
slope pair. All foreign marked ideals are unit there. -/
namespace BiranII.OriginalClusterActualNearOwnPrincipalCentre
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
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem span_pair_map {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (r g : A) :
    (Ideal.span ({r,g} : Set A)).map f = Ideal.span ({f r,f g} : Set B) := by
  rw [Ideal.map_span,Set.image_pair]

theorem actual_original_cluster_near_own_principal_centre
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
      IsOpenImmersion w ∧
      Spec.map (CommRingCat.ofHom ρ') ≫ w = m b ∧
      (∀ q : J × Fin 3, q ≠ b → (m q).ker.comap w = ⊤) ∧
      I.comap w = ofIdealTop ((Ideal.span ({r,g} : Set B)).map
        (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom) := by
  classical
  intro Y m I i t A c₀ v ρ
  let q (j : J) (r : Fin 3) := m (j,r)
  have hR (j : J) :
      (∀ r : Fin 3, IsClosedImmersion (q j r) ∧ q j r ≫
        (originalFiniteProjectiveCenter p).blowupToBase =
          originalPointX₀ (p (label j)).1 (p (label j)).2) ∧
      Function.Injective (fun r : Fin 3 => q j r (⊥ : PrimeSpectrum k)) :=
    actual_original_cluster_native_ray_roster p (label j) (s j) (a j) (e j)
      (hKeep j) (hCoe j) (hRatio j) (o j)
  have hOver (j : J) (r : Fin 3) := ((hR j).1 r).2
  have hWithin (j : J) := (hR j).2
  have hC (j : J) (r : Fin 3) := ((hR j).1 r).1
  have hDisj := actual_original_global_near_roster_disjoint_support p hp label hLabel
    q hOver hWithin hC
  have hdSet : Pairwise (fun a b : J × Fin 3 =>
      Disjoint ((m a).ker.support : Set Y) ((m b).ker.support : Set Y)) := by
    intro x y hxy
    apply Set.disjoint_left.mpr
    intro z hx hy
    have hz := (disjoint_iff_inf_le.mp (hDisj hxy)) (show z ∈
        (m x).ker.support ⊓ (m y).ker.support from ⟨hx,hy⟩)
    change z ∈ (∅ : Set Y) at hz
    exact hz
  have hClosed (j : J × Fin 3) : IsClosedImmersion (m j) := hC j.1 j.2
  let _ : IsOpenImmersion v :=
    actual_original_global_selected_direction_pivot_open p (label b.1) i (s b.1)
      (a b.1 i) (e b.1 i)
  have hm : Spec.map (CommRingCat.ofHom ρ) ≫ v = m b := rfl
  obtain ⟨d,hd,hOpen,hMark,hForeign,hCentre⟩ :=
    actual_native_near_center_own_principal m hClosed hdSet b v ρ hm
  let B := Localization.Away d
  let c : A →+* B := algebraMap A B
  have hPair : RingHom.ker ρ =
      Ideal.span ({c₀ (radial (p (label b.1)) i),c₀ (nativeNearSlopeShift (p (label b.1)) i t)} : Set A) :=
    actual_native_localized_near_direction_kernel_pair (p (label b.1)) i (s b.1) t (hKeep b.1)
  have hMap : (RingHom.ker ρ).map c =
      Ideal.span ({c (c₀ (radial (p (label b.1)) i)),
        c (c₀ (nativeNearSlopeShift (p (label b.1)) i t))} : Set B) :=
    (congrArg (Ideal.map c) hPair).trans (span_pair_map c _ _)
  exact ⟨d,hd,hOpen,hMark,hForeign,hCentre.trans (congrArg
    (fun L : Ideal B => ofIdealTop (L.map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom)) hMap)⟩

end
end BiranII.OriginalClusterActualNearOwnPrincipalCentre
