import BiranIIOriginalOrdinarySingletonGlobalFrame
import BiranIIOriginalMovingDirectionGlobalFirstSmooth
import BiranIINativeFixedMovingMarkedLineRank
import BiranIINativeOfficialOrdinaryMarkedWeightedSections
import BiranIINativeIsoGroundGlobalSections
import EPIPaperICriticalOriginalProjectivePlaneProper

/-! Paper II Eq.(11.3), ordinary-singleton branch. The final singleton
is moved on a genuine ordinary affine line missing every original
proper center. The first blowup, fixed other marks and moving line
stay fixed for all integral tests. The second official blowup and
line are exactly those of the fixed plus moving closed-point roster. -/
namespace BiranII.OriginalFiniteTwoStageOrdinarySingletonConvex
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalFirstSmooth
open BiranII.OriginalOrdinarySingletonOffCenter BiranII.OriginalOrdinarySingletonGlobalFrame
open BiranII.NativeGlobalSelectedDirectionSectionRank BiranII.NativeFixedMovingMarkedLineRank
open BiranII.NativeOfficialOrdinaryMarkedWeightedSections BiranII.NativeIsoGroundGlobalSections
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_finite_two_stage_ordinary_singleton_convex
    (p : ι → k × k) (hp : Function.Injective p)
    {ρ : Type z} [Fintype ρ]
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    let _ : (originalFiniteProjectiveCenter p).blowup.Over (Spec (CommRingCat.of k)) :=
      ⟨originalGlobalFirstGround p⟩
    ∃ a : k, (∀ j, a ≠ (p j).1) ∧
      ∃ hs : MvPolynomial.eval (markCoordinate (a,0)) (ordinarySingletonSeparator p) ≠ 0,
        ∃ v : Spec (CommRingCat.of (ordinarySingletonRing p a)) ⟶
          (originalFiniteProjectiveCenter p).blowup,
          IsOpenImmersion v ∧
          IsPullback (𝟙 (Spec (CommRingCat.of (ordinarySingletonRing p a)))) v
            (ordinarySingletonPlaneChart p a) (originalFiniteProjectiveCenter p).blowupToBase ∧
          v ≫ (originalFiniteProjectiveCenter p).blowupToBase = ordinarySingletonPlaneChart p a ∧
          ∀ (nV : ι → ℕ) (degree : ℤ) (nH : ρ → ℕ) (n : ℕ),
            ∃ D : Polynomial k, D ≠ 0 ∧ (∃ t : k, D.eval t ≠ 0) ∧
              ∀ t : k, D.eval t ≠ 0 →
                let L := originalFiniteProjectiveWeightedLine p nV degree
                let m := originalOrdinarySingletonMark p a hs v t
                let q' : Option ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup) :=
                  fun b => b.elim m q
                let I₂ := ⨅ b, (q' b).ker
                let β₂ := I₂.blowupToBase
                let _ : I₂.blowup.Over (Spec (CommRingCat.of k)) := ⟨β₂ ≫ originalGlobalFirstGround p⟩
                let K (r : ℕ) := m.ker ^ r * ∏ b, (q b).ker ^ nH b
                let L₂ (r : ℕ) := siteTensor ((Scheme.Modules.pullback β₂).obj L) ((K r).comap β₂).sheaf
                m ≫ (originalFiniteProjectiveCenter p).blowupToBase = originalPointX₀ a t ∧
                (∀ b, q' b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k))) ∧
                Function.Injective (fun b => q' b (⊥ : PrimeSpectrum k)) ∧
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
  let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  let _ : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hClosed (b : ρ) : IsClosedImmersion (q b) :=
    isClosedImmersion_of_comp_eq_id π (q b) (hq b)
  obtain ⟨a,ha,hs⟩ := actual_original_ordinary_singleton_separator p
  obtain ⟨v,hOpen,hPB,hv⟩ := actual_original_ordinary_singleton_off_center_lift p hp a
  let _ : IsOpenImmersion v := hOpen
  have hGround : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (nativeRankChartGround (a,0) 0 (ordinarySingletonSeparator p))) :=
    actual_original_ordinary_singleton_lift_over_ground p a v hv
  obtain ⟨hMove,hInj⟩ := actual_original_ordinary_singleton_mark_geometry p a hs v hv
  have hMoveClosed (t : k) : IsClosedImmersion (originalOrdinarySingletonMark p a hs v t) :=
    (hMove t).2.2
  refine ⟨a,ha,hs,v,hOpen,hPB,hv,?_⟩
  intro nV degree nH n
  let L := originalFiniteProjectiveWeightedLine p nV degree
  obtain ⟨hL,hFin⟩ := actual_original_finite_projective_weighted_line_frames_and_finite p hp nV degree
  let _ : Module.Finite k Γ(L,⊤) := hFin
  obtain ⟨eL⟩ := actual_original_ordinary_singleton_weighted_frame p a v hv nV degree
  obtain ⟨D,hD,hEx,hRank⟩ := actual_native_fixed_moving_marked_line_discrete_convex
    (a,0) 0 (ordinarySingletonSeparator p) hs v hGround L hL eL q nH hClosed hDistinct hMoveClosed hInj n
  refine ⟨D,hD,hEx,?_⟩
  intro t ht
  obtain ⟨hApart,hFinite,hR⟩ := hRank t ht
  let m := originalOrdinarySingletonMark p a hs v t
  let q' : Option ρ → (Spec (CommRingCat.of k) ⟶ Y) := fun b => b.elim m q
  let I₂ : Y.IdealSheafData := ⨅ b, (q' b).ker
  let β₂ := I₂.blowupToBase
  let _ : I₂.blowup.Over (Spec (CommRingCat.of k)) := ⟨β₂ ≫ π⟩
  let W (r : ℕ) : Option ρ → ℕ := fun b => b.elim r nH
  let K (r : ℕ) : Y.IdealSheafData := m.ker ^ r * ∏ b, (q b).ker ^ nH b
  let L₂ (r : ℕ) := siteTensor ((Scheme.Modules.pullback β₂).obj L) ((K r).comap β₂).sheaf
  have hBaseAll (b : Option ρ) : q' b ≫ π = 𝟙 (Spec (CommRingCat.of k)) := by
    cases b with
    | none => exact (hMove t).2.1
    | some b => exact hq b
  have hDistinctAll : Function.Injective (fun b : Option ρ => q' b (⊥ : PrimeSpectrum k)) := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => exact (hApart b h).elim
    | some a =>
      cases b with
      | none => exact (hApart a h.symm).elim
      | some b => exact congrArg some (hDistinct h)
  have hK (r : ℕ) : (∏ b : Option ρ, (q' b).ker ^ W r b) = K r :=
    Fintype.prod_option (fun b : Option ρ => (q' b).ker ^ W r b)
  have hTransfer (r : ℕ) : Nonempty (Γ(L₂ r,⊤) ≃ₗ[k]
      Γ(nativeFixedMovingMarkedLine L q nH m r,⊤)) := by
    obtain ⟨E⟩ := (actual_native_official_ordinary_marked_weighted_sections_all
      π q' hBaseAll hDistinctAll L hL (W r)).1
    let e₂ := eqToIso (congrArg (fun J : Y.IdealSheafData =>
      siteTensor ((Scheme.Modules.pullback β₂).obj L) (J.comap β₂).sheaf) (hK r).symm)
    let eBase := eqToIso (congrArg (fun J : Y.IdealSheafData =>
      siteTensor L J.sheaf) (hK r))
    exact ⟨(nativeActualModuleIsoGroundSections k e₂).trans
      (E.trans (nativeActualModuleIsoGroundSections k eBase))⟩
  let E (r : ℕ) := Classical.choice (hTransfer r)
  have hFin₂ (r : ℕ) : Module.Finite k Γ(L₂ r,⊤) := by
    let _ : Module.Finite k Γ(nativeFixedMovingMarkedLine L q nH m r,⊤) := hFinite r
    exact Module.Finite.equiv (E r).symm
  have hDim (r : ℕ) : Module.finrank k Γ(L₂ r,⊤) =
      Module.finrank k Γ(nativeFixedMovingMarkedLine L q nH m r,⊤) := (E r).finrank_eq
  refine ⟨(hMove t).1,hBaseAll,hDistinctAll,hFin₂,?_⟩
  rw [hDim (n+1),hDim n,hDim (n+2)]
  exact hR

end
end BiranII.OriginalFiniteTwoStageOrdinarySingletonConvex
