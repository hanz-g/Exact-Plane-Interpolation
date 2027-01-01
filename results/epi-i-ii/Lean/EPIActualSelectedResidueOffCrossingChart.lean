import BiranIIActualLocalEtaleChartBaseChange
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The actual physical crossing chart on the center-free open descends
on its chosen residue to the original unextended node model. Both native
ground triangles and the full selected open-image equality are retained. -/
namespace EPI.ActualSelectedResidueOffCrossingChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.ActualLocalEtaleChartBaseChange
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_selected_residue_off_crossing_chart
    {L F D P K T : Scheme.{u}} (c : L ⟶ F) (q : F ⟶ K)
    (U : F.Opens) (o : D ⟶ F) (b : P ⟶ T) (g : K ⟶ T)
    (e : D ⟶ pullback b g) (a : T ⟶ K)
    (he : e ≫ pullback.snd b g = o ≫ q)
    (ha : a ≫ g = 𝟙 T)
    [IsOpenImmersion o] [Etale e] [IsIso (c ∣_ U)] :
    let V := o ⁻¹ᵁ U
    let qL := c ≫ q
    let Z := pullback qL a
    ∃ l : V.toScheme ⟶ L,
      IsOpenImmersion l ∧ l ≫ c = V.ι ≫ o ∧
      let j : pullback (pullback.fst qL a) l ⟶ Z :=
        pullback.fst (pullback.fst qL a) l
      ∃ n : pullback (pullback.fst qL a) l ⟶ P,
        IsOpenImmersion j ∧ Etale n ∧
        n ≫ b = j ≫ pullback.snd qL a ∧
        Set.range j = (pullback.fst qL a) ⁻¹' Set.range l := by
  intro V qL Z
  let b' := pullback.snd b g
  obtain ⟨l, hl, hV, hbl⟩ := actual_open_chart_lifts_over_off_center_iso c U o e
  let _ : IsOpenImmersion l := hl
  let _ : Etale (V.ι ≫ e) := hV
  have hLift : l ≫ qL = (V.ι ≫ e) ≫ b' := by
    calc
      l ≫ qL = (l ≫ c) ≫ q := (Category.assoc _ _ _).symm
      _ = (V.ι ≫ o) ≫ q := congrArg (· ≫ q) hbl
      _ = V.ι ≫ (o ≫ q) := Category.assoc _ _ _
      _ = V.ι ≫ (e ≫ b') := congrArg (V.ι ≫ ·) he.symm
      _ = (V.ι ≫ e) ≫ b' := (Category.assoc _ _ _).symm
  obtain ⟨n', hOpen, hEt, _HN, hn⟩ :=
    actual_local_etale_chart_remains_etale_after_ground_change
      (pullback.fst qL a) (pullback.snd qL a) qL a l (V.ι ≫ e) b'
      (IsPullback.of_hasPullback qL a) hLift
  let cM : pullback b' a ⟶ P := pullback.fst b' a ≫ pullback.fst b g
  have HC : IsPullback cM (pullback.snd b' a) b (a ≫ g) :=
    (IsPullback.of_hasPullback b' a).paste_horiz (IsPullback.of_hasPullback b g)
  have HC' : IsPullback cM (pullback.snd b' a) b (𝟙 T) := ha ▸ HC
  let _ : IsIso cM := HC'.isIso_fst_of_isIso
  let _ : Etale n' := hEt
  let n := n' ≫ cM
  have hEtale : Etale n := inferInstanceAs (Etale (n' ≫ cM))
  have hC : cM ≫ b = pullback.snd b' a := HC'.w.trans (Category.comp_id _)
  refine ⟨l, hl, hbl, n, hOpen, hEtale, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (n' ≫ ·) hC).trans hn)
  · exact Scheme.Pullback.range_fst _ _

end
end EPI.ActualSelectedResidueOffCrossingChart
