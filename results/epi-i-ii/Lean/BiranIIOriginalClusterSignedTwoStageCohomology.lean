import BiranIIOriginalClusterSignedTwoStagePlaneSystem
import BiranIIOriginalFiniteTwoStageSignedEuler
import BiranIIOriginalFiniteCanonicalFirstSignedClass

/-! The same literal original two-stage signed line in q:13 has the
homogeneous polynomial section space, finite cohomology, higher
vanishing from degree two, and the signed Euler formula, all on ONE
representative. The first canonical line identity matches the actual
M₁ appearing in the all-degree signed Euler theorem. No choice of
another marked surface, line or polynomial kernel is made. -/
namespace BiranII.OriginalClusterSignedTwoStageCohomology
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
open BiranII.OriginalFiniteCanonicalFirstSignedClass
open BiranII.OriginalFiniteTwoStageSignedEuler

theorem actual_original_cluster_signed_two_stage_cohomology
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
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ) (hn : ∀ r, -1 ≤ nH r) (D : ℕ) :
    let n₁ : I ⊕ J → ℕ := Sum.elim n nV
    let w (j : J) : Orders := ⟨nV j,(nH (j,0)).toNat,(nH (j,1)).toNat,(nH (j,2)).toNat⟩
    let Y := (originalFiniteProjectiveCenter p).blowup
    let π := originalGlobalFirstGround p
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (.inr r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let I₂ : Y.IdealSheafData := ⨅ r, (m r).ker
    let X := I₂.blowup
    let β := I₂.blowupToBase
    let Q := originalFiniteProjectiveWeightedLine p n₁ D
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∃ (hQ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y Q)
      (hCart : ∀ r, ((m r).ker.comap β).IsEffectiveCartier) (M : InvertibleSheaf X),
      mk M = LineBundleClass.pullback β (mk (⟨Q,hQ⟩ : InvertibleSheaf Y)) *
        (∏ r, mk (hCart r).toInvertibleSheaf ^ nH r) ∧
      HasNativeCofinalFrames M.obj ∧
      Nonempty (Γ(M.obj,⊤) ≃ₗ[k] planeSystem p n o D w) ∧
      (∀ j : ℕ, Module.Finite k (Cohomology M.obj j)) ∧
      (∀ j : ℕ, Subsingleton (Cohomology M.obj (j+2))) ∧
      2 * Scheme.Modules.eulerCharBelow k X M.obj 2 =
        2 * ((D+2).choose 2 : ℤ) -
          (∑ i, (n₁ i : ℤ)*((n₁ i : ℤ)+1)) - ∑ r, nH r * (nH r+1) := by
  classical
  intro n₁ w Y π m I₂ X β Q ovY ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  obtain ⟨hInj,_hDisj,hQ,hCart,_hRep,hSections⟩ :=
    actual_original_cluster_signed_two_stage_planeSystem p hp o s hs a e hKeep hOther hCoe hRatio
      n nV nH hn D
  have hbase (r : J × Fin 3) : m r ≫ π = 𝟙 (Spec (CommRingCat.of k)) := by
    have hOver := ((actual_original_cluster_native_ray_roster p (.inr r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (hCoe r.1) (hRatio r.1) (o r.1)).1 r.2).2
    let πP := Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)
    change m r ≫ (originalFiniteProjectiveCenter p).blowupToBase ≫ πP = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ πP) hOver).trans
        (originalPointX₀_over_coefficients (p (.inr r.1)).1 (p (.inr r.1)).2))
  have hFC := actual_original_finite_canonical_first_signed_class p hp n₁ D
  dsimp only [FirstClass] at hFC
  obtain ⟨_hD,_hQ',_hCart₁,hFC'⟩ := hFC
  have hS := actual_original_finite_two_stage_signed_euler p hp m hbase hInj D
    (fun i => (n₁ i : ℤ)) (by intro i; omega) nH hn
  dsimp only [signedResult] at hS
  obtain ⟨_hCart₁',M₁,_hCart₂',M₂,hM₁,hM₂,_hFrame₁,hFrame₂,_hFin₁,hFin₂,
    _hHigh₁,hHigh₂,_hχ₁,hχ₂⟩ := hS
  have hM₁Q : mk M₁ = mk (⟨Q,hQ⟩ : InvertibleSheaf Y) :=
    hM₁.trans hFC'.symm
  let U : LineBundleClass X := ∏ r, mk (_hCart₂' r).toInvertibleSheaf ^ nH r
  let V : LineBundleClass X := ∏ r, mk (hCart r).toInvertibleSheaf ^ nH r
  have hProd : U = V := by
    change (∏ r : J × Fin 3, mk (_hCart₂' r).toInvertibleSheaf ^ nH r) =
      (∏ r : J × Fin 3, mk (hCart r).toInvertibleSheaf ^ nH r)
    exact Finset.prod_congr rfl (fun r _ => rfl)
  have hRaw : mk M₂ = LineBundleClass.pullback β (mk M₁) * U := hM₂
  have hM₂C : mk M₂ = LineBundleClass.pullback β (mk (⟨Q,hQ⟩ : InvertibleSheaf Y)) *
      (∏ r, mk (hCart r).toInvertibleSheaf ^ nH r) :=
    hRaw.trans (congrArg₂ (fun A B : LineBundleClass X => A * B)
      (congrArg (LineBundleClass.pullback β) hM₁Q) hProd)
  exact ⟨hQ,hCart,M₂,hM₂C,hFrame₂,hSections M₂ hM₂C,hFin₂,hHigh₂,hχ₂ 0⟩

end
end BiranII.OriginalClusterSignedTwoStageCohomology
