import BiranIIOriginalMovingDirectionGlobalWeightedFrame
import BiranIIOriginalMovingDirectionGlobalFirstSmooth
import BiranIINativeOfficialOrdinaryMarkedWeightedSections
import BiranIINativeIsoGroundGlobalSections
import BiranIICountableLine
import Mathlib.Data.Set.Countable
import EPIPaperICriticalOriginalProjectivePlaneProper

/-! On each actual selected original exceptional pivot, one countable exceptional
set works simultaneously for every signed degree, every finite proper-point
weight roster, every fixed second-point weight roster and every adjacent moving
order. The same selected chart, same physical mark, and same literal second
official blowup are chosen BEFORE the divisor weights. This is a slope result
on a fixed proper and fixed-near roster, not a full configuration-space claim. -/
namespace BiranII.OriginalFiniteTwoStageVeryGeneralDirection
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIOneMarkedRees EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalWeightedFrame
open BiranII.OriginalMovingDirectionGlobalFirstSmooth
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.NativeFixedMovingMarkedLineRank BiranII.NativeGlobalSelectedDirectionSectionRank
open BiranII.NativeOfficialOrdinaryMarkedWeightedSections
open BiranII.NativeIsoGroundGlobalSections
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] [Uncountable k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_finite_two_stage_very_general_direction
    (p : ι → k × k) (hp : Function.Injective p) (j : ι)
    {ρ : Type z} [Fintype ρ]
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    let _ : (originalFiniteProjectiveCenter p).blowup.Over (Spec (CommRingCat.of k)) :=
      ⟨originalGlobalFirstGround p⟩
    ∃ s : R k, s ≠ 0 ∧
      ∃ hKeep : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0,
        (∀ b : ι, b ≠ j → s ∈ markedIdeal (p b)) ∧
        ∃ (a : Fin 2 → actualReesIndex (center p))
          (e : ∀ i : Fin 2, Cut (center p) (a i) s ≃+* NativeSelectedCutRing (p j) i s),
          (∀ i, (a i).val = s * markedGenerator (p j) i) ∧
          (∀ i f, e i (coefficient (center p) (a i) s f) = nativeSelectedCutBaseCoeff (p j) i s f) ∧
          ∀ i : Fin 2, ∃ bad : Set k, bad.Countable ∧ (∃ t : k, t ∉ bad) ∧
            ∀ t : k, t ∉ bad →
              let m := originalGlobalSelectedDirectionMark p j i s (a i) (e i) hKeep t
              let q' : Option ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup) :=
                fun b => b.elim m q
              let I₂ := ⨅ b, (q' b).ker
              let β₂ := I₂.blowupToBase
              let _ : I₂.blowup.Over (Spec (CommRingCat.of k)) :=
                ⟨β₂ ≫ originalGlobalFirstGround p⟩
              m ≫ (originalFiniteProjectiveCenter p).blowupToBase =
                originalPointX₀ (p j).1 (p j).2 ∧
              (∀ b, q' b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k))) ∧
              Function.Injective (fun b => q' b (⊥ : PrimeSpectrum k)) ∧
              ∀ (nV : ι → ℕ) (degree : ℤ) (nH : ρ → ℕ) (n : ℕ),
                let L := originalFiniteProjectiveWeightedLine p nV degree
                let W (r : ℕ) : Option ρ → ℕ := fun b => b.elim r nH
                let K (r : ℕ) := ∏ b : Option ρ, (q' b).ker ^ W r b
                let L₂ (r : ℕ) := siteTensor ((pullback β₂).obj L) ((K r).comap β₂).sheaf
                (∀ r : ℕ, Module.Finite k Γ(L₂ r,⊤)) ∧
                2 * Module.finrank k Γ(L₂ (n+1),⊤) ≤
                  Module.finrank k Γ(L₂ n,⊤) + Module.finrank k Γ(L₂ (n+2),⊤) + 1 := by
  classical
  intro ov
  let I := originalFiniteProjectiveCenter p
  let Y := I.blowup
  let π := originalGlobalFirstGround p
  let β := I.blowupToBase
  let πP := Proj.toSpecCoeff (R := k) (EPIPaperI.ActualPlaneChartZero.grade k)
  let _ : Y.Over (Spec (CommRingCat.of k)) := ov
  let _ : SmoothOfRelativeDimension 2 π := actual_original_finite_projective_first_blowup_smooth p hp
  let _ : IsProper πP := original_projective_plane_to_coefficient_isProper k
  let _ : IsLocallyNoetherian (originalPlane k) := LocallyOfFiniteType.isLocallyNoetherian πP
  let _ : IsProper β := I.isProper_blowupToBase_of_isLocallyNoetherian
  let _ : IsProper π := inferInstanceAs (IsProper (β ≫ πP))
  let _ : IsSeparated π := inferInstance
  let _ : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hClosed (b : ρ) : IsClosedImmersion (q b) :=
    isClosedImmersion_of_comp_eq_id π (q b) (hq b)
  obtain ⟨s,hs,hKeep,hOther,a,e,hGen,hCoe,_hRatio,hData⟩ :=
    actual_original_finite_selected_global_direction_geometry p hp j
  refine ⟨s,hs,hKeep,hOther,a,e,hGen,hCoe,?_⟩
  intro i
  let v := originalGlobalSelectedDirectionPivot p j i s (a i) (e i)
  let _ : IsOpenImmersion v := (hData i).1
  have hv : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (nativeRankChartGround (p j) i s)) := (hData i).2.1
  let m := originalGlobalSelectedDirectionMark p j i s (a i) (e i) hKeep
  have hMoveClosed (t : k) : IsClosedImmersion (m t) := ((hData i).2.2.1 t).1
  have hMoveInj : Function.Injective (fun t : k => m t (⊥ : PrimeSpectrum k)) := (hData i).2.2.2
  let C := (ι → ℕ) × ℤ × (ρ → ℕ) × ℕ
  let _ : Countable C := inferInstanceAs (Countable ((ι → ℕ) × ℤ × (ρ → ℕ) × ℕ))
  let line (w : C) : Y.Modules := originalFiniteProjectiveWeightedLine p w.1 w.2.1
  have hOp (w : C) :
      ∃ D : Polynomial k, D ≠ 0 ∧ ∀ t : k, D.eval t ≠ 0 →
        (∀ b, m t (⊥ : PrimeSpectrum k) ≠ q b (⊥ : PrimeSpectrum k)) ∧
        (∀ r : ℕ, Module.Finite k Γ(nativeFixedMovingMarkedLine (line w) q w.2.2.1 (m t) r,⊤)) ∧
        2 * Module.finrank k Γ(nativeFixedMovingMarkedLine (line w) q w.2.2.1 (m t) (w.2.2.2+1),⊤) ≤
          Module.finrank k Γ(nativeFixedMovingMarkedLine (line w) q w.2.2.1 (m t) w.2.2.2,⊤) +
          Module.finrank k Γ(nativeFixedMovingMarkedLine (line w) q w.2.2.1 (m t) (w.2.2.2+2),⊤) + 1 := by
    let L := line w
    let nH := w.2.2.1
    let n := w.2.2.2
    obtain ⟨hL,hFin⟩ := actual_original_finite_projective_weighted_line_frames_and_finite
      p hp w.1 w.2.1
    let _ : Module.Finite k Γ(L,⊤) := hFin
    obtain ⟨eL⟩ := actual_original_global_selected_direction_weighted_frame
      p j i s hs hOther (a i) (e i) (hCoe i) w.1 w.2.1
    obtain ⟨D,hD,_hEx,hR⟩ := actual_native_fixed_moving_marked_line_discrete_convex
      (p j) i s hKeep v hv L hL eL q nH hClosed hDistinct hMoveClosed hMoveInj n
    exact ⟨D,hD,hR⟩
  choose D hD hR using hOp
  let bad : Set k := ⋃ w : C, {t | Polynomial.IsRoot (D w) t}
  have hBad : bad.Countable :=
    Set.countable_iUnion (fun w => (Polynomial.finite_setOfPred_isRoot (hD w)).countable)
  have hEx : ∃ t : k, t ∉ bad := by
    obtain ⟨t,ht⟩ := BiranII.line_avoids (K := k) (δ := C) D hD
    refine ⟨t,?_⟩
    intro h
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp h
    have hz : (D w).eval t = 0 := hw
    apply ht w
    simpa only [BiranII.lineEvaluation,Polynomial.coe_aeval_eq_eval] using hz
  refine ⟨bad,hBad,hEx,?_⟩
  intro t ht
  have hEval (w : C) : (D w).eval t ≠ 0 :=
    fun h => ht (Set.mem_iUnion.mpr ⟨w,h⟩)
  let w₀ : C := (fun _ => 0,0,fun _ => 0,0)
  have hApart := (hR w₀ t (hEval w₀)).1
  let m₀ := m t
  let q' : Option ρ → (Spec (CommRingCat.of k) ⟶ Y) := fun b => b.elim m₀ q
  let I₂ : Y.IdealSheafData := ⨅ b, (q' b).ker
  let β₂ := I₂.blowupToBase
  let _ : I₂.blowup.Over (Spec (CommRingCat.of k)) := ⟨β₂ ≫ π⟩
  have hMarked : m₀ ≫ β = originalPointX₀ (p j).1 (p j).2 := ((hData i).2.2.1 t).2
  have hSec : m₀ ≫ π = 𝟙 (Spec (CommRingCat.of k)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun x =>
      x ≫ Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)) hMarked).trans
      (originalPointX₀_over_coefficients (p j).1 (p j).2))
  have hBaseAll (b : Option ρ) : q' b ≫ π = 𝟙 (Spec (CommRingCat.of k)) := by
    cases b with
    | none => exact hSec
    | some b => exact hq b
  have hDistinctAll : Function.Injective (fun b : Option ρ => q' b (⊥ : PrimeSpectrum k)) := by
    intro α γ h
    cases α with
    | none =>
      cases γ with
      | none => rfl
      | some b => exact (hApart b h).elim
    | some a =>
      cases γ with
      | none => exact (hApart a h.symm).elim
      | some b => exact congrArg some (hDistinct h)
  refine ⟨hMarked,hBaseAll,hDistinctAll,?_⟩
  intro nV degree nH n L W K L₂
  let w : C := (nV,degree,nH,n)
  obtain ⟨_,hFinite,hRank⟩ := hR w t (hEval w)
  obtain ⟨hL,_hLfinite⟩ := actual_original_finite_projective_weighted_line_frames_and_finite p hp nV degree
  have hK (r : ℕ) : K r = m₀.ker ^ r * ∏ b, (q b).ker ^ nH b :=
    Fintype.prod_option (fun b : Option ρ => (q' b).ker ^ W r b)
  have hTransfer (r : ℕ) : Nonempty (Γ(L₂ r,⊤) ≃ₗ[k]
      Γ(nativeFixedMovingMarkedLine L q nH m₀ r,⊤)) := by
    obtain ⟨E⟩ := (actual_native_official_ordinary_marked_weighted_sections_all
      π q' hBaseAll hDistinctAll L hL (W r)).1
    let eBase : siteTensor L (K r).sheaf ≅ nativeFixedMovingMarkedLine L q nH m₀ r :=
      eqToIso (congrArg (fun J : Y.IdealSheafData => siteTensor L J.sheaf) (hK r))
    exact ⟨E.trans (nativeActualModuleIsoGroundSections k eBase)⟩
  let E (r : ℕ) := Classical.choice (hTransfer r)
  have hFin (r : ℕ) : Module.Finite k Γ(L₂ r,⊤) := by
    let _ : Module.Finite k Γ(nativeFixedMovingMarkedLine L q nH m₀ r,⊤) := hFinite r
    exact Module.Finite.equiv (E r).symm
  have hDim (r : ℕ) : Module.finrank k Γ(L₂ r,⊤) =
      Module.finrank k Γ(nativeFixedMovingMarkedLine L q nH m₀ r,⊤) := (E r).finrank_eq
  refine ⟨hFin,?_⟩
  rw [hDim (n+1),hDim n,hDim (n+2)]
  exact hRank

end
end BiranII.OriginalFiniteTwoStageVeryGeneralDirection
