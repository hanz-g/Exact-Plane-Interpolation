import BiranIIOriginalClusterNativeNearKernelPlaneSystem
import BiranIIOriginalMovingDirectionGlobalNearDisjointness
import EPI.EndpointPolynomial

/-! The same actual first weighted line, multiplied by the product of
the original three native near-point ideals at each label, has exactly
the original plane-system sections. This identifies the rank before
re-enumerating the moving label in the whole second blowup. -/
namespace BiranII.OriginalClusterNativeFirstProductSections
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIOneMarkedRees EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Quartet EPI.Quartet.Cluster EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionDistinctNearRoster
open BiranII.OriginalMovingDirectionGlobalNearDisjointness
open BiranII.OriginalClusterNearStrictRows
open BiranII.OriginalClusterNativeNearJetReadback
open BiranII.OriginalClusterNativeNearKernelPlaneSystem BiranII.NativeWeightedLineKernel
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] {I : Type w} [Fintype I] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_cluster_native_first_product_sections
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
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℕ) (d : ℕ) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨originalGlobalFirstGround p⟩
    let L := originalFiniteProjectiveWeightedLine p (Sum.elim n nV) d
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (.inr r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let K : Y.IdealSheafData := ∏ r, (m r).ker ^ nH r
    let w (j : J) : Orders := ⟨nV j,nH (j,0),nH (j,1),nH (j,2)⟩
    Nonempty (Γ(siteTensor L K.sheaf,⊤) ≃ₗ[k] planeSystem p n o d w) := by
  classical
  intro Y ov L m K w
  let _ : Y.Over (Spec (CommRingCat.of k)) := ov
  let q (j : J) (r : Fin 3) := m (j,r)
  have hR (j : J) :=
    actual_original_cluster_native_ray_roster p (.inr j) (s j) (a j) (e j)
      (hKeep j) (hCoe j) (hRatio j) (o j)
  have hOver (j : J) (i : Fin 3) : q j i ≫ (originalFiniteProjectiveCenter p).blowupToBase =
      originalPointX₀ (p (.inr j)).1 (p (.inr j)).2 := ((hR j).1 i).2
  have hWithin (j : J) : Function.Injective (fun i : Fin 3 => q j i (⊥ : PrimeSpectrum k)) := (hR j).2
  have hClosed (j : J) (i : Fin 3) : IsClosedImmersion (q j i) := ((hR j).1 i).1
  have hD' : Pairwise (fun r r' : J × Fin 3 => Disjoint (m r).ker.support (m r').ker.support) :=
    actual_original_global_near_roster_disjoint_support p hp Sum.inr (fun _ _ h => Sum.inr.inj h)
      q hOver hWithin hClosed
  have hDisj : Pairwise (fun r r' : J × Fin 3 => Disjoint ((m r).ker.support : Set ↥Y)
      ((m r').ker.support : Set ↥Y)) := by
    intro r r' hr
    apply disjoint_iff_inf_le.mpr
    intro x hx
    exact (disjoint_iff_inf_le.mp (hD' hr)) hx
  obtain ⟨hL,_hFin⟩ := actual_original_finite_projective_weighted_line_frames_and_finite p hp
    (Sum.elim n nV) (d : ℤ)
  obtain ⟨P,_hP⟩ := actual_native_finite_weighted_line_kernel k Finset.univ
    (fun r => (m r).ker) nH K rfl hDisj L hL
  have hNear : Nonempty (LinearMap.ker (nativeGroundWeightedTupleEval k Finset.univ
      (fun r => (m r).ker) nH L) ≃ₗ[k] planeSystem p n o d w) := by
    simpa only [Int.toNat_natCast] using
      actual_original_cluster_native_near_kernel_planeSystem p hp o s hs a e hKeep hOther hCoe
        n nV (fun r => (nH r : ℤ)) d
  obtain ⟨E⟩ := hNear
  exact ⟨P.trans E⟩

end
end BiranII.OriginalClusterNativeFirstProductSections
