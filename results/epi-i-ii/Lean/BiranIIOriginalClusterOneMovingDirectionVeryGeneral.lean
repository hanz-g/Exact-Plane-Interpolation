import BiranIIOriginalSelectedDirectionVeryGeneralSpecialization
import BiranIIOriginalOneMovedNativeRay
import BiranIIOriginalClusterNativeFirstProductSections
import BiranIIOriginalFiniteTwoStageEulerGeometry
import EPI.CriteriaIntersection

/-! On the actual original full marked configuration, fix every other
marked point and move just one first direction along its own exceptional
curve. One actual new quartet family, on the SAME original selected chart,
works for all integer lists. Its actual H⁰ is no larger than the original
one, and its adjacent-order H⁰ satisfies the corrected convexity needed in
§11.1. Hence effectivity (and the tests for real nefness) specializes. -/
namespace BiranII.OriginalClusterOneMovingDirectionVeryGeneral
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
open BiranII.NativeOfficialOrdinaryMarkedWeightedSections BiranII.NativeIsoGroundGlobalSections
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.OriginalClusterNativeFirstProductSections
open BiranII.OriginalSelectedDirectionVeryGeneralSpecialization BiranII.OriginalOneMovedNativeRay
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] [Uncountable k]
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

private def optionComplementEquiv {α : Type*} [DecidableEq α] (x : α) :
    Option {y : α // y ≠ x} ≃ α where
  toFun b := b.elim x Subtype.val
  invFun y := if h : y=x then none else some ⟨y,h⟩
  left_inv := by
    intro b
    cases b with
    | none => simp
    | some y => simp [y.property]
  right_inv := by
    intro y
    by_cases h : y=x <;> simp [h]

theorem actual_original_cluster_one_moving_direction_very_general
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
    (j₀ : J) (r₀ : Fin 3) :
    let _ : DecidableEq J := Classical.decEq J
    let label : J × Fin 3 := (j₀,r₀)
    let i := originalNearPivot (originalClusterRayRoster (o j₀) r₀)
    let m := originalGlobalSelectedDirectionMark p (.inr j₀) i (s j₀)
      (a j₀ i) (e j₀ i) (hKeep j₀)
    let near (c : J → Cluster k) (r : J × Fin 3) :=
      originalSelectedNearRayMark p (.inr r.1) (s r.1) (a r.1) (e r.1)
        (hKeep r.1) (originalClusterRayRoster (c r.1) r.2)
    ∃ (t : k) (c : J → Cluster k),
      (∀ j, j≠j₀ → c j=o j) ∧ (∀ j, (c j).v = (o j).v) ∧
      near c label = m t ∧ (∀ r, r≠label → near c r = near o r) ∧
      (∀ (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℕ) (d h : ℕ),
        let H (b : ℕ) (r : J × Fin 3) := if r=label then b else nH r
        let w (b : ℕ) (j : J) : Orders := ⟨nV j,H b (j,0),H b (j,1),H b (j,2)⟩
        let F (O : J → Cluster k) (b : ℕ) := EPI.Endpoint.dimensions p n O (w b) (d+1)
        2*F c (h+1) ≤ F c h + F c (h+2) + 1 ∧ F c h ≤ F o h) ∧
      (∀ (n : I → ℕ) (w : J → Orders) (d : ℕ),
        Criteria.EffectiveAt n c w p d → Criteria.EffectiveAt n o w p d) := by
  classical
  intro dec label i m near
  let _ : DecidableEq J := dec
  let Y := (originalFiniteProjectiveCenter p).blowup
  let π := originalGlobalFirstGround p
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  have hGeom := actual_original_finite_first_geometry p hp
  let _ : SmoothOfRelativeDimension 2 π := hGeom.2.2
  let _ : IsProper π := hGeom.2.1
  let _ : IsSeparated π := inferInstance
  have hData (j : J) :=
    actual_original_cluster_native_ray_roster p (.inr j) (s j) (a j) (e j)
      (hKeep j) (hCoe j) (hRatio j) (o j)
  let q0 (j : J) (r : Fin 3) := near o (j,r)
  have hOver (j : J) (r : Fin 3) : q0 j r ≫ (originalFiniteProjectiveCenter p).blowupToBase =
      originalPointX₀ (p (.inr j)).1 (p (.inr j)).2 := ((hData j).1 r).2
  have hWithin (j : J) : Function.Injective (fun r : Fin 3 => q0 j r (⊥ : PrimeSpectrum k)) := (hData j).2
  have hInjOld : Function.Injective (fun r : J × Fin 3 => near o r (⊥ : PrimeSpectrum k)) :=
    actual_original_global_near_roster_injective p hp Sum.inr (fun _ _ h => Sum.inr.inj h)
      q0 hOver hWithin
  have hGround (r : J × Fin 3) : near o r ≫ π = 𝟙 (Spec (CommRingCat.of k)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun f =>
      f ≫ Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)) (hOver r.1 r.2)).trans
      (originalPointX₀_over_coefficients (p (.inr r.1)).1 (p (.inr r.1)).2))
  let ρ := {r : J × Fin 3 // r ≠ label}
  let q : ρ → (Spec (CommRingCat.of k) ⟶ Y) := fun r => near o r.val
  let E : Option ρ ≃ J × Fin 3 := optionComplementEquiv label
  let t₀ := originalNearSlope (originalClusterRayRoster (o j₀) r₀)
  have hOldMark : m t₀ = near o label := rfl
  have hQGround (b : ρ) : q b ≫ π = 𝟙 (Spec (CommRingCat.of k)) := hGround b.val
  have hQInj : Function.Injective (fun b : ρ => q b (⊥ : PrimeSpectrum k)) :=
    fun _ _ h => Subtype.ext (hInjOld h)
  have hApart₀ (b : ρ) : m t₀ (⊥ : PrimeSpectrum k) ≠ q b (⊥ : PrimeSpectrum k) := by
    intro h
    rw [hOldMark] at h
    exact b.property (hInjOld h).symm
  obtain ⟨bad,_hBad,⟨t,ht⟩,hOpen⟩ :=
    actual_original_selected_direction_very_general_specialization
      p hp (.inr j₀) i (s j₀) (hs j₀) (hOther j₀)
      (a j₀ i) (e j₀ i) (hCoe j₀ i) (hKeep j₀) q hQGround hQInj t₀ hApart₀
  let q' (z : k) : Option ρ → (Spec (CommRingCat.of k) ⟶ Y) := fun b => b.elim (m z) q
  let I₂ (z : k) : Y.IdealSheafData := ⨅ b, (q' z b).ker
  let X₂ (z : k) := (I₂ z).blowup
  let β₂ (z : k) := (I₂ z).blowupToBase
  let _ : (X₂ t).Over (Spec (CommRingCat.of k)) := ⟨β₂ t ≫ π⟩
  let _ : (X₂ t₀).Over (Spec (CommRingCat.of k)) := ⟨β₂ t₀ ≫ π⟩
  obtain ⟨hApart,_hMarked,hBase,hDistinct,hRanks⟩ := hOpen t ht
  have hLocalApart (r : Fin 3) (hr : r≠r₀) :
      m t (⊥ : PrimeSpectrum k) ≠ near o (j₀,r) (⊥ : PrimeSpectrum k) := by
    have hNe : (j₀,r) ≠ label := fun hh => hr (congrArg Prod.snd hh)
    exact hApart ⟨(j₀,r),hNe⟩
  obtain ⟨c₀,hc₀,hMoved,hFixed₀⟩ :=
    actual_original_one_moved_native_ray p (.inr j₀) (s j₀) (a j₀) (e j₀)
      (hCoe j₀) (hKeep j₀) (hRatio j₀) (o j₀) r₀ (o j₀).v t hLocalApart
  let c := Function.update o j₀ c₀
  have hC₀ : c j₀=c₀ := Function.update_self _ _ _
  have hC (j : J) (hj : j≠j₀) : c j=o j := Function.update_of_ne hj _ _
  have hCV (j : J) : (c j).v=(o j).v := by
    by_cases hj : j=j₀
    · subst j
      rw [hC₀,hc₀]
    · rw [hC j hj]
  have hMoved' : near c label=m t := by
    change originalSelectedNearRayMark p (.inr j₀) (s j₀) (a j₀) (e j₀)
      (hKeep j₀) (originalClusterRayRoster (c j₀) r₀) = _
    rw [hC₀]
    exact hMoved
  have hFixed (r : J × Fin 3) (hr : r≠label) : near c r = near o r := by
    rcases r with ⟨j,r⟩
    by_cases hj : j=j₀
    · subst j
      have hNe : r≠r₀ := fun h => hr (Prod.ext rfl h)
      change originalSelectedNearRayMark p (.inr j₀) (s j₀) (a j₀) (e j₀)
        (hKeep j₀) (originalClusterRayRoster (c j₀) r) = _
      rw [hC₀]
      exact hFixed₀ r hNe
    · change originalSelectedNearRayMark p (.inr j) (s j) (a j) (e j)
        (hKeep j) (originalClusterRayRoster (c j) r) = _
      rw [hC j hj]
  have hRoster (b : Option ρ) : q' t b = near c (E b) := by
    cases b with
    | none => exact hMoved'.symm
    | some r => exact (hFixed r.val r.property).symm
  have hRoster₀ (b : Option ρ) : q' t₀ b = near o (E b) := by
    cases b with
    | none => exact hOldMark
    | some r => rfl
  have hBase₀ (b : Option ρ) : q' t₀ b ≫ π = 𝟙 (Spec (CommRingCat.of k)) :=
    (congrArg (fun f => f ≫ π) (hRoster₀ b)).trans (hGround (E b))
  have hDistinct₀ : Function.Injective (fun b : Option ρ => q' t₀ b (⊥ : PrimeSpectrum k)) := by
    intro b b' h
    apply E.injective
    apply hInjOld
    exact (congrArg (fun f => f (⊥ : PrimeSpectrum k)) (hRoster₀ b)).symm.trans
      (h.trans (congrArg (fun f => f (⊥ : PrimeSpectrum k)) (hRoster₀ b')))
  have hAll (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℕ) (d h : ℕ) :
      let H (b : ℕ) (r : J × Fin 3) := if r=label then b else nH r
      let w (b : ℕ) (j : J) : Orders := ⟨nV j,H b (j,0),H b (j,1),H b (j,2)⟩
      let F (O : J → Cluster k) (b : ℕ) := EPI.Endpoint.dimensions p n O (w b) (d+1)
      2*F c (h+1) ≤ F c h + F c (h+2) + 1 ∧ F c h ≤ F o h := by
    intro H w F
    let n₁ : I ⊕ J → ℕ := Sum.elim n nV
    let L := originalFiniteProjectiveWeightedLine p n₁ (d : ℤ)
    let nFix (r : ρ) := nH r.val
    let W (r : ℕ) (b : Option ρ) := b.elim r nFix
    let K (z : k) (r : ℕ) : Y.IdealSheafData := ∏ b, (q' z b).ker ^ W r b
    let L₂ (z : k) (r : ℕ) := siteTensor ((pullback (β₂ z)).obj L) ((K z r).comap (β₂ z)).sheaf
    have hTest := hRanks n₁ (d : ℤ) nFix h
    obtain ⟨_hFinite,hConv,hUpper⟩ := hTest
    obtain ⟨hL,_hFin⟩ := actual_original_finite_projective_weighted_line_frames_and_finite p hp n₁ (d : ℤ)
    have hWeights (r : ℕ) (b : Option ρ) : W r b = H r (E b) := by
      cases b with
      | none => exact (ite_eq_left rfl).symm
      | some a => exact (ite_eq_right a.property).symm
    have hDim (z : k) (O : J → Cluster k)
        (hMark : ∀ b, q' z b=near O (E b))
        (hBaseZ : ∀ b, q' z b ≫ π = 𝟙 (Spec (CommRingCat.of k)))
        (hInjZ : Function.Injective (fun b : Option ρ => q' z b (⊥ : PrimeSpectrum k))) (r : ℕ) :
        let _ : (X₂ z).Over (Spec (CommRingCat.of k)) := ⟨β₂ z ≫ π⟩
        Module.finrank k Γ(L₂ z r,⊤) = F O r := by
      intro ovZ
      let _ : (X₂ z).Over (Spec (CommRingCat.of k)) := ovZ
      let KFull : Y.IdealSheafData := ∏ b, (near O b).ker ^ H r b
      have hK : K z r=KFull :=
        Fintype.prod_equiv E _ _ (fun b => by rw [hMark b,hWeights r b])
      obtain ⟨P⟩ := (actual_native_official_ordinary_marked_weighted_sections_all
        π (q' z) hBaseZ hInjZ L hL (W r)).1
      let eK : siteTensor L (K z r).sheaf ≅ siteTensor L KFull.sheaf :=
        eqToIso (congrArg (fun Q : Y.IdealSheafData => siteTensor L Q.sheaf) hK)
      obtain ⟨Q⟩ := actual_original_cluster_native_first_product_sections p hp O s hs a e
        hKeep hOther hCoe hRatio n nV (H r) d
      exact (P.trans ((nativeActualModuleIsoGroundSections k eK).trans Q)).finrank_eq
    have hD (r : ℕ) : Module.finrank k Γ(L₂ t r,⊤) = F c r := hDim t c hRoster hBase hDistinct r
    have hD₀ (r : ℕ) : Module.finrank k Γ(L₂ t₀ r,⊤) = F o r := hDim t₀ o hRoster₀ hBase₀ hDistinct₀ r
    refine ⟨?_,?_⟩
    · change 2*Module.finrank k Γ(L₂ t (h+1),⊤) ≤ Module.finrank k Γ(L₂ t h,⊤) +
        Module.finrank k Γ(L₂ t (h+2),⊤) + 1 at hConv
      rw [hD (h+1),hD h,hD (h+2)] at hConv
      exact hConv
    · change Module.finrank k Γ(L₂ t h,⊤) ≤ Module.finrank k Γ(L₂ t₀ h,⊤) at hUpper
      rw [hD h,hD₀ h] at hUpper
      exact hUpper
  refine ⟨t,c,hC,hCV,hMoved',hFixed,hAll,?_⟩
  intro n w d hEff
  let nV (j : J) := (w j).l
  let nH (r : J × Fin 3) := (![ (w r.1).p,(w r.1).q,(w r.1).r] : Fin 3 → ℕ) r.2
  let h := nH label
  let H (b : ℕ) (r : J × Fin 3) := if r=label then b else nH r
  let w' (b : ℕ) (j : J) : Orders := ⟨nV j,H b (j,0),H b (j,1),H b (j,2)⟩
  have hH (r : J × Fin 3) : H h r = nH r := by
    by_cases hr : r=label
    · subst r
      exact ite_eq_left rfl
    · exact ite_eq_right hr
  have hW : w' h=w := by
    funext j
    change (⟨nV j,H h (j,0),H h (j,1),H h (j,2)⟩ : Orders) = w j
    rw [hH,hH,hH]
    change (⟨(w j).l,(w j).p,(w j).q,(w j).r⟩ : Orders) = w j
    cases w j; rfl
  have hUpper := (hAll n nV nH d h).2
  change EPI.Endpoint.dimensions p n c (w' h) (d+1) ≤ EPI.Endpoint.dimensions p n o (w' h) (d+1) at hUpper
  rw [hW] at hUpper
  exact (Criteria.positive_iff n o w p d).mp
    (lt_of_lt_of_le ((Criteria.positive_iff n c w p d).mpr hEff) hUpper)

end
end BiranII.OriginalClusterOneMovingDirectionVeryGeneral
