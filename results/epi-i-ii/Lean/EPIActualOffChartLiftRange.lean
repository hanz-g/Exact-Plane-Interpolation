import EPIActualSelectedResidueOffCrossingChart

/-! Exact point range of the already constructed native off-center chart
lift. No separate choice of lift and no change of the marked chart. -/
namespace EPI.ActualOffChartLiftRange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_off_chart_lift_range
    {L F D : Scheme.{u}} (c : L ⟶ F) (U : F.Opens) (o : D ⟶ F)
    [IsIso (c ∣_ U)] (l : (o ⁻¹ᵁ U).toScheme ⟶ L)
    (hl : l ≫ c = (o ⁻¹ᵁ U).ι ≫ o) :
    Set.range l = c ⁻¹' (Set.range o ∩ (U : Set ↥F)) := by
  let V := o ⁻¹ᵁ U
  let W := c ⁻¹ᵁ U
  have hValue (v : ↥V.toScheme) : c (l v) = o (V.ι v) :=
    (Scheme.Hom.comp_apply l c v).symm.trans
      ((congrArg (fun f : V.toScheme ⟶ F => f v) hl).trans
        (Scheme.Hom.comp_apply V.ι o v))
  have hRestr (z : ↥W.toScheme) : U.ι ((c ∣_ U) z) = c (W.ι z) :=
    (Scheme.Hom.comp_apply (c ∣_ U) U.ι z).symm.trans
      ((congrArg (fun f : W.toScheme ⟶ F => f z) (morphismRestrict_ι c U)).trans
        (Scheme.Hom.comp_apply W.ι c z))
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    change c (l v) ∈ Set.range o ∩ (U : Set ↥F)
    rw [hValue]
    exact ⟨⟨V.ι v, rfl⟩, v.property⟩
  · intro hy
    change c y ∈ Set.range o ∩ (U : Set ↥F) at hy
    obtain ⟨⟨x, hx⟩, hyU⟩ := hy
    let v : ↥V.toScheme := ⟨x, show o x ∈ U from hx.symm ▸ hyU⟩
    have hc : c (l v) = c y := (hValue v).trans hx
    let z : ↥W.toScheme := ⟨l v, show c (l v) ∈ U from hc.symm ▸ hyU⟩
    let w : ↥W.toScheme := ⟨y, hyU⟩
    have hInc : U.ι ((c ∣_ U) z) = U.ι ((c ∣_ U) w) :=
      (hRestr z).trans (hc.trans (hRestr w).symm)
    have hEq : (c ∣_ U) z = (c ∣_ U) w :=
      U.ι.isOpenEmbedding.injective hInc
    have hzw : z = w := (c ∣_ U).homeomorph.injective hEq
    exact ⟨v, congrArg W.ι hzw⟩

theorem actual_selected_residue_off_crossing_chart_at_point
    {L F D P K T : Scheme.{u}} (c : L ⟶ F) (q : F ⟶ K)
    (U : F.Opens) (o : D ⟶ F) (b : P ⟶ T) (g : K ⟶ T)
    (e : D ⟶ pullback b g) (a : T ⟶ K)
    (he : e ≫ pullback.snd b g = o ≫ q) (ha : a ≫ g = 𝟙 T)
    [IsOpenImmersion o] [Etale e] [IsIso (c ∣_ U)]
    (z : ↥(pullback (c ≫ q) a))
    (hz : c (pullback.fst (c ≫ q) a z) ∈ Set.range o ∩ (U : Set ↥F)) :
    let V := o ⁻¹ᵁ U
    let qL := c ≫ q
    let Z := pullback qL a
    ∃ l : V.toScheme ⟶ L,
      IsOpenImmersion l ∧ l ≫ c = V.ι ≫ o ∧
      let j : pullback (pullback.fst qL a) l ⟶ Z :=
        pullback.fst (pullback.fst qL a) l
      ∃ n : pullback (pullback.fst qL a) l ⟶ P,
        IsOpenImmersion j ∧ Etale n ∧
        n ≫ b = j ≫ pullback.snd qL a ∧ z ∈ Set.range j := by
  intro V qL Z
  obtain ⟨l, hl, hbl, n, hOpen, hEt, hGround, hRange⟩ :=
    EPI.ActualSelectedResidueOffCrossingChart.actual_selected_residue_off_crossing_chart
      c q U o b g e a he ha
  have hPoint : pullback.fst qL a z ∈ Set.range l := by
    rw [actual_off_chart_lift_range c U o l hbl]
    exact hz
  refine ⟨l, hl, hbl, n, hOpen, hEt, hGround, ?_⟩
  rw [hRange]
  exact hPoint

end
end EPI.ActualOffChartLiftRange
