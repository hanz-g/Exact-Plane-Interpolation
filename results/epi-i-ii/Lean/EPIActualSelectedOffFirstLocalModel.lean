import EPIActualOriginalFirstZeroFibreLocalModelCover

/-! On the unchanged off-center region of the actual second cut, any
local model of the original first fibre transfers through the same
Cartesian physical base change and chosen residue. A smooth first chart
stays smooth, and a node chart stays étale over the original node. -/
namespace EPI.ActualSelectedOffFirstLocalModel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.ActualLocalEtaleChartBaseChange
open EPI.ActualOffChartLiftRange
open EPI.ActualOriginalFirstZeroFibreLocalModelCover
open EPI.ActualOriginalSecondSelectedSeamCrossingCover
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- Pull the given actual first chart to its physical cut and then
to the already selected residue, retaining the same off-center point. -/
private theorem actual_selected_off_etale_chart_from_first
    {k : Type u} [Field k] {L F X K H P : Scheme.{u}}
    (c : L ⟶ F) (q : F ⟶ K) (a : F ⟶ X)
    (p : X ⟶ Spec (CommRingCat.of k)) (g : K ⟶ Spec (CommRingCat.of k))
    (HA : IsPullback a q p g)
    (α : Spec (CommRingCat.of k) ⟶ K) (hα : α ≫ g = 𝟙 (Spec (CommRingCat.of k)))
    (U : F.Opens) [IsIso (c ∣_ U)]
    (j : H ⟶ X) (η : H ⟶ P) (b : P ⟶ Spec (CommRingCat.of k))
    [IsOpenImmersion j] [Etale η] (h : j ≫ p = η ≫ b)
    (z : ↥(pullback (c ≫ q) α))
    (hz : c (pullback.fst (c ≫ q) α z) ∈ U)
    (hPoint : a (c (pullback.fst (c ≫ q) α z)) ∈ Set.range j) :
    ∃ (T : Scheme.{u}) (l : T ⟶ pullback (c ≫ q) α) (n : T ⟶ P),
      IsOpenImmersion l ∧ Etale n ∧ n ≫ b = l ≫ pullback.snd (c ≫ q) α ∧
      z ∈ Set.range l := by
  obtain ⟨e,hO,hE,_HE,he⟩ :=
    actual_local_etale_chart_remains_etale_after_ground_change a q p g j η b HA h
  let o := pullback.fst a j
  let _ : IsOpenImmersion o := hO
  let _ : Etale e := hE
  have hRange : c (pullback.fst (c ≫ q) α z) ∈ Set.range o := by
    change c (pullback.fst (c ≫ q) α z) ∈ Set.range (pullback.fst a j)
    rw [Scheme.Pullback.range_fst]
    exact hPoint
  obtain ⟨l,_hl,_hbl,n,hOpen,hEt,hGround,hz'⟩ :=
    actual_selected_residue_off_crossing_chart_at_point c q U o b g e α he hα z ⟨hRange,hz⟩
  exact ⟨_, pullback.fst (pullback.fst (c ≫ q) α) l, n, hOpen, hEt, hGround, hz'⟩

theorem actual_selected_off_first_local_model_at
    {k : Type u} [Field k] {L F X K : Scheme.{u}}
    (c : L ⟶ F) (q : F ⟶ K) (a : F ⟶ X)
    (p : X ⟶ Spec (CommRingCat.of k)) (g : K ⟶ Spec (CommRingCat.of k))
    (HA : IsPullback a q p g)
    (α : Spec (CommRingCat.of k) ⟶ K) (hα : α ≫ g = 𝟙 (Spec (CommRingCat.of k)))
    (U : F.Opens) [IsIso (c ∣_ U)]
    (z : ↥(pullback (c ≫ q) α))
    (hz : c (pullback.fst (c ≫ q) α z) ∈ U)
    (hLocal : NativeCentralLocalChartAt k p (a (c (pullback.fst (c ≫ q) α z)))) :
    NativeCentralLocalChartAt k (pullback.snd (c ≫ q) α) z := by
  unfold NativeCentralLocalChartAt at hLocal ⊢
  rcases hLocal with ⟨H,j,hO,hSm,hPoint⟩ | ⟨pivot,H,j,η,hO,hEt,hGround,hPoint⟩
  · let _ : IsOpenImmersion j := hO
    let _ : Etale (𝟙 H) := inferInstance
    obtain ⟨T,l,n,hO',hEt',hGround',hz'⟩ :=
      actual_selected_off_etale_chart_from_first c q a p g HA α hα U
        j (𝟙 H) (j ≫ p) (Category.id_comp _).symm z hz hPoint
    let _ : Etale n := hEt'
    let _ : SmoothOfRelativeDimension 0 n := inferInstance
    let _ : SmoothOfRelativeDimension 2 (j ≫ p) := hSm
    have hSm' : SmoothOfRelativeDimension 2 (l ≫ pullback.snd (c ≫ q) α) :=
      hGround' ▸ (inferInstanceAs (SmoothOfRelativeDimension (0 + 2) (n ≫ (j ≫ p))))
    exact Or.inl ⟨T,l,hO',hSm',hz'⟩
  · let _ : IsOpenImmersion j := hO
    let _ : Etale η := hEt
    obtain ⟨T,l,n,hO',hEt',hGround',hz'⟩ :=
      actual_selected_off_etale_chart_from_first c q a p g HA α hα U j η
        (nativeSelectedNodeGround k pivot) hGround.symm z hz hPoint
    exact Or.inr ⟨pivot,T,l,n,hO',hEt',hGround',hz'⟩

end
end EPI.ActualSelectedOffFirstLocalModel
