import BiranIIOriginalClusterSignedTwoStagePlaneSystem
import BiranIINativeOfficialMarkedRetainedLineComparison
import BiranIIOriginalFiniteCanonicalFirstSignedClass
import BiranIIOriginalFiniteTwoStageTotalClassEulerFamily

/-! Actual optional retained near centers of the original four-point
configuration, all first proper labels unchanged. The native H⁰ of the
actual retained total-coordinate line is the SAME original planeSystem.
Omitting zero near weights uses the native ideal-line equality, not a
new choice of directions, dimension argument or rank computation. -/
namespace BiranII.OriginalClusterRetainedPlaneSystem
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
open BiranII.NativeOfficialMarkedRetainedLineComparison
open BiranII.OriginalFiniteCanonicalFirstSignedClass
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalFiniteTwoStageEulerGeometry
open Scheme.IdealSheafData


theorem actual_original_cluster_retained_planeSystem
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
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℕ) (d : ℕ)
    (keep : J → Bool) (hZero : ∀ r : J × Fin 3, keep r.1 = false → nH r = 0) :
    let v : I ⊕ J → ℕ := Sum.elim n nV
    let w (j : J) : Orders := ⟨nV j,nH (j,0),nH (j,1),nH (j,2)⟩
    let Ret := {j : J // keep j = true} × Fin 3
    let ιR (r : Ret) : J × Fin 3 := (r.1.val,r.2)
    let I₁ := originalFiniteProjectiveCenter p
    let Y := I₁.blowup
    let β₁ := I₁.blowupToBase
    let π := originalGlobalFirstGround p
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (.inr r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let mR (r : Ret) := m (ιR r)
    let I₂ : Y.IdealSheafData := ⨅ r, (mR r).ker
    let X := I₂.blowup
    let β := I₂.blowupToBase
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    (∀ r, mR r ≫ π = 𝟙 (Spec (CommRingCat.of k))) ∧
    Function.Injective (fun r : Ret => mR r (⊥ : PrimeSpectrum k)) ∧
    ∃ (hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β₁).IsEffectiveCartier)
      (hCart₂ : ∀ r, ((mR r).ker.comap β).IsEffectiveCartier),
      let C := originalFiniteTwoStageTotalClass p mR hCart₁ hCart₂ d v (fun r => nH (ιR r))
      (∃ M : InvertibleSheaf X, mk M = C ∧ HasNativeCofinalFrames M.obj) ∧
      ∀ N : InvertibleSheaf X, mk N = C →
        Nonempty (Γ(N.obj,⊤) ≃ₗ[k] planeSystem p n o d w) := by
  classical
  intro v w Ret ιR I₁ Y β₁ π m mR I₂ X β ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  have hiR : Function.Injective ιR := by
    intro r r' h
    have h₁ : r.1.val = r'.1.val := congrArg (fun x : J × Fin 3 => x.1) h
    have h₂ : r.2 = r'.2 := congrArg (fun x : J × Fin 3 => x.2) h
    exact Prod.ext (Subtype.ext h₁) h₂
  let nZ (r : J × Fin 3) : ℤ := nH r
  have hOff (r : J × Fin 3) (hr : r ∉ Set.range ιR) : (nZ r).toNat = 0 := by
    have h : keep r.1 = false := by
      cases hK : keep r.1
      · rfl
      · exact (hr ⟨(⟨r.1,hK⟩,r.2),rfl⟩).elim
    exact hZero r h
  have hbase (r : J × Fin 3) : m r ≫ π = 𝟙 (Spec (CommRingCat.of k)) := by
    have hOver := ((actual_original_cluster_native_ray_roster p (.inr r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (hCoe r.1) (hRatio r.1) (o r.1)).1 r.2).2
    let πP := Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)
    change m r ≫ β₁ ≫ πP = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ πP) hOver).trans
        (originalPointX₀_over_coefficients (p (.inr r.1)).1 (p (.inr r.1)).2))
  have hFull := actual_original_cluster_signed_two_stage_planeSystem
    p hp o s hs a e hKeep hOther hCoe hRatio n nV nZ (by intro r; change -1 ≤ (nH r : ℤ); omega) d
  obtain ⟨hInj,_hDisj,_hQ₀,_hC₀,_hRep₀,hRows₀⟩ := hFull
  have hFirst := actual_original_finite_first_geometry p hp
  let _ : IsProper π := hFirst.2.1
  let _ : SmoothOfRelativeDimension 2 π := hFirst.2.2
  let _ : IsSeparated π := inferInstance
  let Q := originalFiniteProjectiveWeightedLine p v (d : ℤ)
  have hQ := (actual_original_finite_projective_weighted_line_frames_and_finite p hp v (d : ℤ)).1
  obtain ⟨_hCart,hCartR,hRep,hRepR,hRows,hRowsR⟩ :=
    actual_native_official_marked_retained_line_comparison π m hbase hInj Q hQ nZ
      (by intro r; change -1 ≤ (nH r : ℤ); omega) ιR hiR hOff
  let Xall := (⨅ r, (m r).ker : Y.IdealSheafData).blowup
  let βall := (⨅ r, (m r).ker : Y.IdealSheafData).blowupToBase
  let _ : Xall.Over (Spec (CommRingCat.of k)) := ⟨βall ≫ π⟩
  obtain ⟨M,hM,_hMFrame⟩ := hRep
  obtain ⟨EA⟩ := hRows M hM
  obtain ⟨PA⟩ := hRows₀ M hM
  have hFC := actual_original_finite_canonical_first_signed_class p hp v d
  dsimp only [FirstClass] at hFC
  obtain ⟨hD,_hQ',hCart₁,hFC'⟩ := hFC
  refine ⟨fun r => hbase (ιR r),fun r r' h => hiR (hInj h),hCart₁,hCartR,?_⟩
  intro C
  let QB : InvertibleSheaf Y := ⟨Q,actual_native_cofinal_line_isInvertible Q hQ⟩
  let DP : InvertibleSheaf (originalPlane k) :=
    ⟨Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) (d : ℤ),
      actual_native_cofinal_line_isInvertible _ hD⟩
  let E₁ (i : I ⊕ J) : LineBundleClass Y := mk (hCart₁ i).toInvertibleSheaf
  let E₂ (r : Ret) : LineBundleClass X := mk (hCartR r).toInvertibleSheaf
  have hQB : mk QB = LineBundleClass.pullback β₁ (mk DP) *
      ∏ i, E₁ i ^ (v i : ℤ) := hFC'
  have hDP : mk DP = originalPlaneHyperplaneClass k ^ (d : ℤ) :=
    actual_original_plane_twist_class k d
  have hQB' : mk QB = LineBundleClass.pullback β₁ (originalPlaneHyperplaneClass k ^ (d : ℤ)) *
      ∏ i, E₁ i ^ (v i : ℤ) := by
    rw [hQB,hDP]
  have hP : LineBundleClass.pullback β (∏ i, E₁ i ^ (v i : ℤ)) =
      ∏ i, LineBundleClass.pullback β (E₁ i ^ (v i : ℤ)) :=
    map_prod (LineBundleClass.pullbackHom β) (fun i => E₁ i ^ (v i : ℤ)) Finset.univ
  let CR : LineBundleClass X := LineBundleClass.pullback β (mk QB) *
      ∏ r : Ret, E₂ r ^ nZ (ιR r)
  have hCR : CR = C := by
    change LineBundleClass.pullback β (mk QB) * (∏ r : Ret, E₂ r ^ nZ (ιR r)) =
      LineBundleClass.pullback (β ≫ β₁) (originalPlaneHyperplaneClass k) ^ (d : ℤ) *
        (∏ i, LineBundleClass.pullback β (E₁ i) ^ (v i : ℤ)) *
        ∏ r : Ret, E₂ r ^ nZ (ιR r)
    rw [hQB',LineBundleClass.pullback_mul,hP]
    simp only [LineBundleClass.pullback_zpow,LineBundleClass.pullback_comp]
  obtain ⟨N,hN,hNFrame⟩ := hRepR
  refine ⟨⟨N,hN.trans hCR,hNFrame⟩,?_⟩
  intro N' hN'
  obtain ⟨ER⟩ := hRowsR N' (hN'.trans hCR.symm)
  exact ⟨ER.trans (EA.symm.trans PA)⟩

end
end BiranII.OriginalClusterRetainedPlaneSystem
