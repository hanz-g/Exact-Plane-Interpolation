import BiranIIOriginalFiniteTwoStageVeryGeneralDirection
import BiranIIOriginalFiniteTwoStageEulerGeometry
import BiranIIActualNativeMovingDirectionSpecializationUpper

/-! One countable exceptional set on the SAME supplied physical
direction chart, containing no assumed equality of ranks. For
every original degree and weight list, a single chosen direction
has both the actual adjacent-order convexity and no greater H⁰
than at the specified original t₀. Both are read on the actual
second official blowups, with the fixed labels untouched. -/
namespace BiranII.OriginalSelectedDirectionVeryGeneralSpecialization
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
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.NativeFixedMovingMarkedLineRank BiranII.NativeGlobalSelectedDirectionSectionRank
open BiranII.NativeOfficialOrdinaryMarkedWeightedSections
open BiranII.NativeIsoGroundGlobalSections
open BiranII.NativeMovingDirectionSpecializationUpper
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] [Uncountable k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

omit [CharZero k] [Uncountable k] in
private theorem closed_support_disjoint {Y : Scheme.{u}}
    (a b : Spec (CommRingCat.of k) ⟶ Y)
    [IsClosedImmersion a] [IsClosedImmersion b]
    (h : a (⊥ : PrimeSpectrum k) ≠ b (⊥ : PrimeSpectrum k)) :
    Disjoint (a.ker.support : Set ↥Y) (b.ker.support : Set ↥Y) := by
  let _ : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  rw [Scheme.Hom.support_ker,a.isClosedEmbedding.isClosed_range.closure_eq,
    Scheme.Hom.support_ker,b.isClosedEmbedding.isClosed_range.closure_eq,Set.disjoint_left]
  rintro x ⟨v,rfl⟩ ⟨z,hz⟩
  have hv : v = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
  have hz' : z = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
  exact h ((congrArg a hv).symm.trans (hz.symm.trans (congrArg b hz')))

theorem actual_original_selected_direction_very_general_specialization
    (p : ι → k × k) (hp : Function.Injective p) (j : ι) (i : Fin 2)
    (s : R k) (hs : s ≠ 0)
    (hOther : ∀ b : ι, b ≠ j → s ∈ markedIdeal (p b))
    (a : actualReesIndex (center p))
    (e : Cut (center p) a s ≃+* NativeSelectedCutRing (p j) i s)
    (hCoe : ∀ f : R k, e (coefficient (center p) a s f) = nativeSelectedCutBaseCoeff (p j) i s f)
    (hKeep : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    {ρ : Type z} [Fintype ρ]
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k)))
    (t₀ : k)
    (hApart₀ : ∀ b, originalGlobalSelectedDirectionMark p j i s a e hKeep t₀
      (⊥ : PrimeSpectrum k) ≠ q b (⊥ : PrimeSpectrum k)) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let π := originalGlobalFirstGround p
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let m := originalGlobalSelectedDirectionMark p j i s a e hKeep
    let q' (t : k) : Option ρ → (Spec (CommRingCat.of k) ⟶ Y) := fun b => b.elim (m t) q
    let I₂ (t : k) : Y.IdealSheafData := ⨅ b, (q' t b).ker
    let X₂ (t : k) := (I₂ t).blowup
    let β₂ (t : k) := (I₂ t).blowupToBase
    let _ : (X₂ t₀).Over (Spec (CommRingCat.of k)) := ⟨β₂ t₀ ≫ π⟩
    ∃ bad : Set k, bad.Countable ∧ (∃ t : k, t ∉ bad) ∧
      ∀ t : k, t ∉ bad →
        let _ : (X₂ t).Over (Spec (CommRingCat.of k)) := ⟨β₂ t ≫ π⟩
        (∀ b, m t (⊥ : PrimeSpectrum k) ≠ q b (⊥ : PrimeSpectrum k)) ∧
        m t ≫ (originalFiniteProjectiveCenter p).blowupToBase =
          originalPointX₀ (p j).1 (p j).2 ∧
        (∀ b, q' t b ≫ π = 𝟙 (Spec (CommRingCat.of k))) ∧
        Function.Injective (fun b => q' t b (⊥ : PrimeSpectrum k)) ∧
        ∀ (nV : ι → ℕ) (degree : ℤ) (nH : ρ → ℕ) (n : ℕ),
          let L := originalFiniteProjectiveWeightedLine p nV degree
          let W (r : ℕ) : Option ρ → ℕ := fun b => b.elim r nH
          let K (z : k) (r : ℕ) := ∏ b, (q' z b).ker ^ W r b
          let L₂ (z : k) (r : ℕ) := siteTensor ((pullback (β₂ z)).obj L) ((K z r).comap (β₂ z)).sheaf
          (∀ r : ℕ, Module.Finite k Γ(L₂ t r,⊤)) ∧
          2 * Module.finrank k Γ(L₂ t (n+1),⊤) ≤
            Module.finrank k Γ(L₂ t n,⊤) + Module.finrank k Γ(L₂ t (n+2),⊤) + 1 ∧
          Module.finrank k Γ(L₂ t n,⊤) ≤ Module.finrank k Γ(L₂ t₀ n,⊤) := by
  classical
  intro Y π ov m q' I₂ X₂ β₂ ov₀
  let _ : Y.Over (Spec (CommRingCat.of k)) := ov
  let _ : (X₂ t₀).Over (Spec (CommRingCat.of k)) := ov₀
  have hGeom := actual_original_finite_first_geometry p hp
  let _ : IsProper π := hGeom.2.1
  let _ : SmoothOfRelativeDimension 2 π := hGeom.2.2
  let _ : IsSeparated π := inferInstance
  let v := originalGlobalSelectedDirectionPivot p j i s a e
  let _ : IsOpenImmersion v := actual_original_global_selected_direction_pivot_open p j i s a e
  have hv : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (nativeRankChartGround (p j) i s)) :=
    actual_original_global_selected_direction_pivot_over_ground p j i s a e hCoe
  have hClosed (b : ρ) : IsClosedImmersion (q b) :=
    isClosedImmersion_of_comp_eq_id π (q b) (hq b)
  have hMoveClosed (t : k) : IsClosedImmersion (m t) :=
    actual_original_global_selected_direction_mark_closed p j i s a e hCoe hKeep t
  have hMoveInj : Function.Injective (fun t : k => m t (⊥ : PrimeSpectrum k)) :=
    actual_original_global_selected_direction_point_injective p j i s a e hKeep
  have hsF : Pairwise (fun a b =>
      Disjoint (((q a).ker).support : Set ↥Y) (((q b).ker).support : Set ↥Y)) := by
    intro a b hab
    let _ : IsClosedImmersion (q a) := hClosed a
    let _ : IsClosedImmersion (q b) := hClosed b
    exact closed_support_disjoint (q a) (q b) (fun h => hab (hDistinct h))
  have hMoveSupp (t : k) (ht : ∀ b, m t (⊥ : PrimeSpectrum k) ≠ q b (⊥ : PrimeSpectrum k)) :
      ∀ b, Disjoint ((m t).ker.support : Set ↥Y) (((q b).ker).support : Set ↥Y) := by
    intro b
    let _ : IsClosedImmersion (m t) := hMoveClosed t
    let _ : IsClosedImmersion (q b) := hClosed b
    exact closed_support_disjoint (m t) (q b) (ht b)
  let C := (ι → ℕ) × ℤ × (ρ → ℕ) × ℕ
  let _ : Countable C := inferInstanceAs (Countable ((ι → ℕ) × ℤ × (ρ → ℕ) × ℕ))
  let line (w : C) : Y.Modules := originalFiniteProjectiveWeightedLine p w.1 w.2.1
  have hOp (w : C) :
      ∃ D : Polynomial k, D ≠ 0 ∧ ∀ t : k, D.eval t ≠ 0 →
        (∀ b, m t (⊥ : PrimeSpectrum k) ≠ q b (⊥ : PrimeSpectrum k)) ∧
        (∀ r : ℕ, Module.Finite k Γ(nativeFixedMovingMarkedLine (line w) q w.2.2.1 (m t) r,⊤)) ∧
        2 * Module.finrank k Γ(nativeFixedMovingMarkedLine (line w) q w.2.2.1 (m t) (w.2.2.2+1),⊤) ≤
          Module.finrank k Γ(nativeFixedMovingMarkedLine (line w) q w.2.2.1 (m t) w.2.2.2,⊤) +
          Module.finrank k Γ(nativeFixedMovingMarkedLine (line w) q w.2.2.1 (m t) (w.2.2.2+2),⊤) + 1 ∧
        Module.finrank k Γ(nativeFixedMovingMarkedLine (line w) q w.2.2.1 (m t) w.2.2.2,⊤) ≤
          Module.finrank k Γ(nativeFixedMovingMarkedLine (line w) q w.2.2.1 (m t₀) w.2.2.2,⊤) := by
    let L := line w
    let nH := w.2.2.1
    let n := w.2.2.2
    obtain ⟨hL,hFin⟩ := actual_original_finite_projective_weighted_line_frames_and_finite
      p hp w.1 w.2.1
    let _ : Module.Finite k Γ(L,⊤) := hFin
    obtain ⟨eL⟩ := actual_original_global_selected_direction_weighted_frame
      p j i s hs hOther a e hCoe w.1 w.2.1
    obtain ⟨D,hD,_hEx,hR⟩ := actual_native_fixed_moving_marked_line_discrete_convex
      (p j) i s hKeep v hv L hL eL q nH hClosed hDistinct hMoveClosed hMoveInj n
    obtain ⟨P,hP,hU⟩ := actual_native_fixed_moving_marked_line_specialization_upper
      (p j) i s hKeep v hv L hL eL q nH n t₀ hsF (hMoveSupp t₀ hApart₀)
    have hP₀ : P ≠ 0 := by
      intro h
      exact hP (by rw [h,Polynomial.eval_zero])
    refine ⟨D*P,mul_ne_zero hD hP₀,fun t ht => ?_⟩
    rw [Polynomial.eval_mul] at ht
    obtain ⟨hApart,hFinite,hRank⟩ := hR t (left_ne_zero_of_mul ht)
    exact ⟨hApart,hFinite,hRank,hU t (right_ne_zero_of_mul ht) (hMoveSupp t hApart)⟩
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
  have hMarked (t : k) : m t ≫ (originalFiniteProjectiveCenter p).blowupToBase =
      originalPointX₀ (p j).1 (p j).2 :=
    actual_original_global_selected_direction_mark_over_base p j i s a e hCoe hKeep t
  have hSec (t : k) : m t ≫ π = 𝟙 (Spec (CommRingCat.of k)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun x =>
      x ≫ Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)) (hMarked t)).trans
      (originalPointX₀_over_coefficients (p j).1 (p j).2))
  have hBaseAll (t : k) (b : Option ρ) : q' t b ≫ π = 𝟙 (Spec (CommRingCat.of k)) := by
    cases b with
    | none => exact hSec t
    | some b => exact hq b
  have hDistinctAll (t : k) (hApart : ∀ b, m t (⊥ : PrimeSpectrum k) ≠ q b (⊥ : PrimeSpectrum k)) :
      Function.Injective (fun b : Option ρ => q' t b (⊥ : PrimeSpectrum k)) := by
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
  refine ⟨bad,hBad,hEx,?_⟩
  intro t ht ovT
  let _ : (X₂ t).Over (Spec (CommRingCat.of k)) := ovT
  have hEval (w : C) : (D w).eval t ≠ 0 :=
    fun h => ht (Set.mem_iUnion.mpr ⟨w,h⟩)
  let w₀ : C := (fun _ => 0,0,fun _ => 0,0)
  have hApart := (hR w₀ t (hEval w₀)).1
  refine ⟨hApart,hMarked t,hBaseAll t,hDistinctAll t hApart,?_⟩
  intro nV degree nH n L W K L₂
  let w : C := (nV,degree,nH,n)
  obtain ⟨_,hFinite,hRank,hUpper⟩ := hR w t (hEval w)
  obtain ⟨hL,_hLfinite⟩ := actual_original_finite_projective_weighted_line_frames_and_finite
    p hp nV degree
  have hK (z : k) (r : ℕ) : K z r = (m z).ker ^ r * ∏ b, (q b).ker ^ nH b :=
    Fintype.prod_option (fun b : Option ρ => (q' z b).ker ^ W r b)
  have hTransfer (z : k)
      (hz : ∀ b, m z (⊥ : PrimeSpectrum k) ≠ q b (⊥ : PrimeSpectrum k)) (r : ℕ) :
      let _ : (X₂ z).Over (Spec (CommRingCat.of k)) := ⟨β₂ z ≫ π⟩
      Nonempty (Γ(L₂ z r,⊤) ≃ₗ[k] Γ(nativeFixedMovingMarkedLine L q nH (m z) r,⊤)) := by
    intro ovZ
    let _ : (X₂ z).Over (Spec (CommRingCat.of k)) := ovZ
    obtain ⟨E⟩ := (actual_native_official_ordinary_marked_weighted_sections_all
      π (q' z) (hBaseAll z) (hDistinctAll z hz) L hL (W r)).1
    let eBase : siteTensor L (K z r).sheaf ≅ nativeFixedMovingMarkedLine L q nH (m z) r :=
      eqToIso (congrArg (fun J : Y.IdealSheafData => siteTensor L J.sheaf) (hK z r))
    exact ⟨E.trans (nativeActualModuleIsoGroundSections k eBase)⟩
  let E (r : ℕ) := Classical.choice (hTransfer t hApart r)
  let E₀ (r : ℕ) := Classical.choice (hTransfer t₀ hApart₀ r)
  have hFin (r : ℕ) : Module.Finite k Γ(L₂ t r,⊤) := by
    let _ : Module.Finite k Γ(nativeFixedMovingMarkedLine L q nH (m t) r,⊤) := hFinite r
    exact Module.Finite.equiv (E r).symm
  have hDim (r : ℕ) : Module.finrank k Γ(L₂ t r,⊤) =
      Module.finrank k Γ(nativeFixedMovingMarkedLine L q nH (m t) r,⊤) := (E r).finrank_eq
  have hDim₀ (r : ℕ) : Module.finrank k Γ(L₂ t₀ r,⊤) =
      Module.finrank k Γ(nativeFixedMovingMarkedLine L q nH (m t₀) r,⊤) := (E₀ r).finrank_eq
  refine ⟨hFin,?_,?_⟩
  · rw [hDim (n+1),hDim n,hDim (n+2)]
    exact hRank
  · rw [hDim n,hDim₀ n]
    exact hUpper

end
end BiranII.OriginalSelectedDirectionVeryGeneralSpecialization
