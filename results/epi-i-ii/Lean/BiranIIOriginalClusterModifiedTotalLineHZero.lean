import BiranIIOriginalClusterSignedTwoStagePlaneSystem
import BiranIIOriginalClusterOrderAtSigned
import EPI.DirectionsGluing

/-! The actual original row modifications are realized by the signed
line on the same marked surface. This gives the individual hZero
in (7.6)/(q:7) for the class written in total proper and near
exceptional coordinates. Its equality with the strict-transform
shift of A is a separate actual Picard theorem. -/
namespace BiranII.OriginalClusterModifiedTotalLineHZero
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
open BiranII.OriginalClusterOrderAtSigned Classical

theorem actual_original_cluster_modified_total_line_hZero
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
    (n : I → ℕ) (A B : Finset (Odd o)) (T : Finset (Even o))
    (hAB : Disjoint A B) (D : ℕ) :
    let _ : DecidableEq J := Classical.decEq J
    let δ (j : J) : ℤ := if lowers o B j then -1 else if raises o A T j then 1 else 0
    let nV (j : J) : ℕ := (((o j).v.l : ℤ) + δ j).toNat
    let nH (r : J × Fin 3) : ℤ :=
      (![ ((o r.1).v.p : ℤ),((o r.1).v.q : ℤ),((o r.1).v.r : ℤ)] : Fin 3 → ℤ) r.2 - δ r.1
    let n₁ : I ⊕ J → ℕ := Sum.elim n nV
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
    Function.Injective (fun r : J × Fin 3 => m r (⊥ : PrimeSpectrum k)) ∧
    Pairwise (fun a b : J × Fin 3 => Disjoint (m a).ker.support (m b).ker.support) ∧
    ∃ (hQ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y Q)
      (hCart : ∀ r, ((m r).ker.comap β).IsEffectiveCartier),
      let C := LineBundleClass.pullback β (mk (⟨Q,hQ⟩ : InvertibleSheaf Y)) *
        (∏ r, mk (hCart r).toInvertibleSheaf ^ nH r)
      (∃ M : InvertibleSheaf X, mk M = C ∧ HasNativeCofinalFrames M.obj) ∧
      ∀ (N : InvertibleSheaf X), mk N = C →
        Nonempty (Γ(N.obj,⊤) ≃ₗ[k] planeSystem p n o D (orderAt o A B T)) ∧
          Module.finrank k Γ(N.obj,⊤) = EPI.Quartet.Cluster.hZero p n o D A B T := by
  classical
  intro dec δ nV nH n₁ Y π m I₂ X β Q ovY ovX
  let _ : DecidableEq J := dec
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  have hn (r : J × Fin 3) : -1 ≤ nH r := by
    rcases r with ⟨j,i⟩
    obtain ⟨_,_,_,hp₀,_,hq₀,_,hr₀,_⟩ :=
      actual_original_orderAt_signed_clipping o A B T hAB j
    fin_cases i
    · exact hp₀
    · exact hq₀
    · exact hr₀
  let w (j : J) : Orders :=
    ⟨nV j,(nH (j,0)).toNat,(nH (j,1)).toNat,(nH (j,2)).toNat⟩
  have hW : w = orderAt o A B T := by
    funext j
    obtain ⟨_,_,hl,_,hp₀,_,hq₀,_,hr₀⟩ :=
      actual_original_orderAt_signed_clipping o A B T hAB j
    have h0 : nV j = (orderAt o A B T j).l := hl
    have h1 : (nH (j,0)).toNat = (orderAt o A B T j).p := hp₀
    have h2 : (nH (j,1)).toNat = (orderAt o A B T j).q := hq₀
    have h3 : (nH (j,2)).toNat = (orderAt o A B T j).r := hr₀
    calc
      w j = (⟨(orderAt o A B T j).l,(orderAt o A B T j).p,
          (orderAt o A B T j).q,(orderAt o A B T j).r⟩ : Orders) := by
        change (⟨nV j,(nH (j,0)).toNat,(nH (j,1)).toNat,(nH (j,2)).toNat⟩ : Orders) = _
        rw [h0,h1,h2,h3]
      _ = orderAt o A B T j := by
        cases orderAt o A B T j
        rfl
  have hSigned := actual_original_cluster_signed_two_stage_planeSystem
    p hp o s hs a e hKeep hOther hCoe hRatio n nV nH hn D
  obtain ⟨hInj,hDisj,hQ,hCart,hRep,hSections⟩ := hSigned
  refine ⟨hInj,hDisj,hQ,hCart,hRep,?_⟩
  intro N hN
  obtain ⟨E⟩ := hSections N hN
  let E' : Γ(N.obj,⊤) ≃ₗ[k] planeSystem p n o D w := E
  have eW : planeSystem p n o D w = planeSystem p n o D (orderAt o A B T) :=
    congrArg (planeSystem p n o D) hW
  let T' := E'.trans (LinearEquiv.ofEq _ _ eW)
  exact ⟨⟨T'⟩,T'.finrank_eq⟩

end
end BiranII.OriginalClusterModifiedTotalLineHZero
