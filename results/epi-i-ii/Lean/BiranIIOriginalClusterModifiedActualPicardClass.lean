import BiranIIOriginalClusterSignedStrictShift
import BiranIIOriginalFiniteCanonicalFirstSignedClass
import BiranIIOriginalClusterOrderAtSigned

/-! Actual §7 Picard shift on the same selected original marked surface.
The original first weighted line is identified using its actual signed
Picard-class theorem. The actual strict exceptional divisor identity
then gives all odd insertion/zero-restriction and even zero-restriction
shifts, including fixed near exceptional order −1. -/
namespace BiranII.OriginalClusterModifiedActualPicardClass
open BiranII.OriginalClusterOfficialStrictTotalGlobal
open BiranII.OriginalClusterTotalProperCartier
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.OriginalClusterNearOfficialLocalProduct
open BiranII.NativeMarkedStrictProductGluing
open EPIPaperI.OriginalLabelledPointDisjointness
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open EPIOneMarkedRees BiranII EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Quartet EPI.Quartet.Cluster Classical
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
variable {k : Type u} [Field k] [CharZero k] {I : Type w} [Fintype I] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

open BiranII.OriginalClusterOfficialStrictTotalClass


open BiranII.OriginalClusterSignedStrictShift
open BiranII.OriginalFiniteCanonicalFirstSignedClass
open BiranII.OriginalClusterOrderAtSigned
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.NativeCofinalLineOfficialInvertible EPI.ActualOpenDualFrame
open BiranII.OriginalPlaneNonnegativeEulerInputs

theorem actual_original_cluster_modified_actual_Picard_class
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (o : J → Cluster k) (s : J → R k)
    (a : ∀ _j : J, Fin 2 → actualReesIndex (center p))
    (e : ∀ (j : J) (i : Fin 2), Cut (center p) (a j i) (s j) ≃+*
      NativeSelectedCutRing (p (.inr j)) i (s j))
    (hKeep : ∀ j, MvPolynomial.eval (markCoordinate (p (.inr j))) (s j) ≠ 0)
    (hCoe : ∀ j i f, e j i (coefficient (center p) (a j i) (s j) f) =
      nativeSelectedCutBaseCoeff (p (.inr j)) i (s j) f)
    (hRatio : ∀ (j : J) (i : Fin 2), e j i (includeChart (center p) (a j i) (s j)
        (reesChartRatio (center p) (a j i) (a j i.rev))) =
      localizedDirectionCoefficient (p (.inr j)) i (nativeCoeff (p (.inr j)) i (s j))
        (EPI.Incidence.Coble.PlaneBlowup.slope (p (.inr j)) i)) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (.inr r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let I₂ : Y.IdealSheafData := ⨅ r, (m r).ker
    let β := I₂.blowupToBase
    let D (b : I ⊕ J) := (originalPointX₀ (p b).1 (p b).2).ker.comap
      (originalFiniteProjectiveCenter p).blowupToBase
    let S (b : I ⊕ J) := (I₂.blowupMap (D b).subschemeι).ker
    let F (r : J × Fin 3) := (m r).ker.comap β
    ∃ (_hD : ∀ b, (D b).IsEffectiveCartier)
      (hS : ∀ b, (S b).IsEffectiveCartier)
      (hF : ∀ r, (F r).IsEffectiveCartier),
      let _ : DecidableEq J := Classical.decEq J
      ∀ (n : I → ℕ) (d : ℕ) (A B : Finset (Odd o)) (T : Finset (Even o)), Disjoint A B →
        let δ (j : J) : ℤ := if lowers o B j then -1 else if raises o A T j then 1 else 0
        let n₀ : I ⊕ J → ℕ := Sum.elim n (fun j => (o j).v.l)
        let n₁ : I ⊕ J → ℕ := Sum.elim n (fun j => (((o j).v.l : ℤ) + δ j).toNat)
        let w (r : J × Fin 3) : ℤ :=
          (![ ((o r.1).v.p : ℤ),((o r.1).v.q : ℤ),((o r.1).v.r : ℤ)] : Fin 3 → ℤ) r.2
        let Q (v : I ⊕ J → ℕ) : InvertibleSheaf Y :=
          ⟨originalFiniteProjectiveWeightedLine p v (d : ℤ),
            actual_native_cofinal_line_isInvertible _
              (actual_original_finite_projective_weighted_line_frames_and_finite p hp v (d : ℤ)).1⟩
        LineBundleClass.pullback β (mk (Q n₁)) *
            (∏ r, mk (hF r).toInvertibleSheaf ^ (w r - δ r.1)) =
          (LineBundleClass.pullback β (mk (Q n₀)) *
            (∏ r, mk (hF r).toInvertibleSheaf ^ w r)) *
            ∏ j, mk (hS (.inr j)).toInvertibleSheaf ^ δ j := by
  classical
  intro Y m I₂ β D S F
  obtain ⟨hD,hS,hF,hShift⟩ := actual_original_cluster_signed_strict_shift p hp o s a e hKeep hCoe hRatio
  refine ⟨hD,hS,hF,?_⟩
  intro dec n d A B T hAB δ n₀ n₁ w Q
  let _ : DecidableEq J := dec
  let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
  let H := LineBundleClass.pullback β₁
    (mk (⟨Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) (d : ℤ),
      actual_native_cofinal_line_isInvertible _ (actual_original_plane_nonnegative_cofinal k d)⟩ :
        InvertibleSheaf (originalPlane k)))
  let dC (b : I ⊕ J) := mk (hD b).toInvertibleSheaf
  let sC (j : J) := mk (hS (.inr j)).toInvertibleSheaf
  let fC (r : J × Fin 3) := mk (hF r).toInvertibleSheaf
  have hFirst (v : I ⊕ J → ℕ) :
      mk (Q v) = H * ∏ b, dC b ^ (v b : ℤ) := by
    have h := actual_original_finite_canonical_first_signed_class p hp v d
    dsimp only [FirstClass] at h
    obtain ⟨_hD',_hQ',_hCart',hEq⟩ := h
    exact hEq
  have hWt (j : J) : (n₁ (.inr j) : ℤ) = (o j).v.l + δ j := by
    have hδ : δ j = (if lowers o B j then -1 else if raises o A T j then 1 else 0) := by
      by_cases hL : lowers o B j
      · simp only [δ,ite_eq_left hL]
      · by_cases hR : raises o A T j
        · simp only [δ,ite_eq_right hL,ite_eq_left hR]
        · simp only [δ,ite_eq_right hL,ite_eq_right hR]
    have hn : 0 ≤ ((o j).v.l : ℤ) + δ j := by
      rw [hδ]
      exact (actual_original_orderAt_signed_clipping o A B T hAB j).2.1
    exact Int.toNat_of_nonneg hn
  have hProd :
      (∏ j : J, dC (.inr j) ^ (n₁ (.inr j) : ℤ)) =
        (∏ j : J, dC (.inr j) ^ (n₀ (.inr j) : ℤ)) *
          ∏ j : J, dC (.inr j) ^ δ j := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    calc
      _ = dC (.inr j) ^ ((o j).v.l + δ j : ℤ) := congrArg (fun z : ℤ => dC (.inr j) ^ z) (hWt j)
      _ = _ := zpow_add (dC (.inr j)) ((o j).v.l : ℤ) (δ j)
  have hFirstShift :
      mk (Q n₁) = mk (Q n₀) * ∏ j : J, dC (.inr j) ^ δ j := by
    have hSum (v : I ⊕ J → ℕ) :
        (∏ b : I ⊕ J, dC b ^ (v b : ℤ)) =
          (∏ i : I, dC (.inl i) ^ (v (.inl i) : ℤ)) *
            ∏ j : J, dC (.inr j) ^ (v (.inr j) : ℤ) := by
      rw [Fintype.prod_sum_type]
    rw [hFirst n₁,hFirst n₀,hSum n₁,hSum n₀,hProd]
    change H * ((∏ i : I, dC (.inl i) ^ (n i : ℤ)) *
        ((∏ j : J, dC (.inr j) ^ (n₀ (.inr j) : ℤ)) *
           ∏ j : J, dC (.inr j) ^ δ j)) =
      (H * ((∏ i : I, dC (.inl i) ^ (n i : ℤ)) *
          ∏ j : J, dC (.inr j) ^ (n₀ (.inr j) : ℤ))) *
        ∏ j : J, dC (.inr j) ^ δ j
    ac_rfl
  have hPull :
      LineBundleClass.pullback β (mk (Q n₁)) = LineBundleClass.pullback β (mk (Q n₀)) *
        (∏ j : J, LineBundleClass.pullback β (dC (.inr j)) ^ δ j) := by
    rw [hFirstShift,LineBundleClass.pullback_mul]
    have hEq := map_prod (LineBundleClass.pullbackHom β)
      (fun j : J => dC (.inr j) ^ δ j) Finset.univ
    change LineBundleClass.pullback β (∏ j : J, dC (.inr j) ^ δ j) =
      ∏ j : J, LineBundleClass.pullback β (dC (.inr j) ^ δ j) at hEq
    rw [hEq]
    simp only [LineBundleClass.pullback_zpow]
  have hNear :
      (∏ r : J × Fin 3, fC r ^ (w r - δ r.1)) =
        (∏ r : J × Fin 3, fC r ^ w r) * ∏ r : J × Fin 3, fC r ^ (-δ r.1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r _
    rw [sub_eq_add_neg,zpow_add]
  have hS' :
      (∏ j : J, LineBundleClass.pullback β (dC (.inr j)) ^ δ j) *
        (∏ r : J × Fin 3, fC r ^ (-δ r.1)) =
          ∏ j : J, sC j ^ δ j := hShift δ
  change LineBundleClass.pullback β (mk (Q n₁)) *
      (∏ r : J × Fin 3, fC r ^ (w r - δ r.1)) =
    (LineBundleClass.pullback β (mk (Q n₀)) * (∏ r : J × Fin 3, fC r ^ w r)) *
      ∏ j : J, sC j ^ δ j
  rw [hPull,hNear,← hS']
  ac_rfl

end
end BiranII.OriginalClusterModifiedActualPicardClass
