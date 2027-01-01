import BiranIIOriginalClusterNativeNearJetReadback
import BiranIIOriginalMovingDirectionGlobalNearDisjointness
import BiranIINativeOfficialOrdinaryMarkedSignedKernel
import BiranIIOriginalMovingDirectionGlobalFirstSmooth
import EPIPaperICriticalOriginalProjectivePlaneProper

/-! The actual signed second blowup on the union of the unchanged
three near marks of each original cluster. The existing ordinary
signed kernel theorem now applies on the original smooth first B. -/
namespace BiranII.OriginalClusterActualNearSecondKernel
open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPIOneMarkedRees EPI.MarkedCenter EPI.CobleReesSeparatorCut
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
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_cluster_signed_second_kernel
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
    (nV : ι → ℕ) (d : ℤ) (nH : J × Fin 3 → ℤ) (hn : ∀ r, -1 ≤ nH r) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let π := originalGlobalFirstGround p
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (label r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let I : Y.IdealSheafData := ⨅ r, (m r).ker
    let X := I.blowup
    let β := I.blowupToBase
    let Q := originalFiniteProjectiveWeightedLine p nV d
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    let v (r : J × Fin 3) := (nH r).toNat
    let K : Y.IdealSheafData := ∏ r, (m r).ker ^ v r
    let T := nativeGroundWeightedTupleEval k Finset.univ (fun r => (m r).ker) v Q
    Function.Injective (fun r : J × Fin 3 => m r (⊥ : PrimeSpectrum k)) ∧
    Pairwise (fun a b : J × Fin 3 => Disjoint (m a).ker.support (m b).ker.support) ∧
    ∃ (hQ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y Q) (hCart : ∀ r, ((m r).ker.comap β).IsEffectiveCartier),
      let C := LineBundleClass.pullback β (mk (⟨Q,hQ⟩ : InvertibleSheaf Y)) *
        (∏ r, mk (hCart r).toInvertibleSheaf ^ nH r)
      (∃ M : InvertibleSheaf X, mk M = C ∧ HasNativeCofinalFrames M.obj) ∧
      ∀ (N : InvertibleSheaf X), mk N = C →
        ∃ E : Γ(N.obj,⊤) ≃ₗ[k] Γ(siteTensor Q K.sheaf,⊤),
          ∃ E' : Γ(N.obj,⊤) ≃ₗ[k] LinearMap.ker T,
            ∀ x, (E' x).val = (nativeIdealLineMultiplication K Q).app ⊤ (E x) := by
  classical
  intro Y π m I X β Q ovY ovX v K T
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let q (j : J) (i : Fin 3) := m (j,i)
  have hR (j : J) :
      (∀ i : Fin 3, IsClosedImmersion (q j i) ∧ q j i ≫
        (originalFiniteProjectiveCenter p).blowupToBase =
          originalPointX₀ (p (label j)).1 (p (label j)).2) ∧
      Function.Injective (fun i : Fin 3 => q j i (⊥ : PrimeSpectrum k)) :=
    actual_original_cluster_native_ray_roster p (label j) (s j) (a j) (e j)
      (hKeep j) (hCoe j) (hRatio j) (o j)
  have hOver (j : J) (i : Fin 3) := ((hR j).1 i).2
  have hWithin (j : J) := (hR j).2
  have hClosed (j : J) (i : Fin 3) := ((hR j).1 i).1
  have hInj : Function.Injective (fun r : J × Fin 3 => m r (⊥ : PrimeSpectrum k)) :=
    actual_original_global_near_roster_injective p hp label hLabel q hOver hWithin
  have hDisj : Pairwise (fun a b : J × Fin 3 => Disjoint (m a).ker.support (m b).ker.support) :=
    actual_original_global_near_roster_disjoint_support p hp label hLabel q hOver hWithin hClosed
  have hbase (r : J × Fin 3) : m r ≫ π = 𝟙 (Spec (CommRingCat.of k)) := by
    let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
    let πP := Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)
    change m r ≫ β₁ ≫ πP = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ πP) (hOver r.1 r.2)).trans
        (originalPointX₀_over_coefficients (p (label r.1)).1 (p (label r.1)).2))
  let _ : SmoothOfRelativeDimension 2 π := actual_original_finite_projective_first_blowup_smooth p hp
  let I₁ := originalFiniteProjectiveCenter p
  let β₁ := I₁.blowupToBase
  let πP := Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)
  let _ : IsProper πP := original_projective_plane_to_coefficient_isProper k
  let _ : IsLocallyNoetherian (originalPlane k) := LocallyOfFiniteType.isLocallyNoetherian πP
  let _ : IsProper β₁ := I₁.isProper_blowupToBase_of_isLocallyNoetherian
  let _ : IsProper π := inferInstanceAs (IsProper (β₁ ≫ πP))
  let _ : IsSeparated π := inferInstance
  obtain ⟨hQ,_⟩ := actual_original_finite_projective_weighted_line_frames_and_finite p hp nV d
  obtain ⟨hCart,hRep,hKernel⟩ :=
    actual_native_official_ordinary_marked_signed_kernel π m hbase hInj Q hQ nH hn
  exact ⟨hInj,hDisj,actual_native_cofinal_line_isInvertible Q hQ,hCart,hRep,hKernel⟩

end
end BiranII.OriginalClusterActualNearSecondKernel
