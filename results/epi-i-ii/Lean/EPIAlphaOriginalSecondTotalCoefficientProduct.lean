import EPIAlphaOriginalSecondPairChartProduct
import EPIAlphaOriginalSecondCenterRegularPair
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-! Global multiplicity-one ideal product for the actual Alpha second
blowup, using the actual regular-pair cover of the original old
surface and the actual coefficient-open complement. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.RadialChart
universe u
open TopologicalSpace

private theorem ideal_eq_of_actual_open_neighborhoods {X : Scheme.{u}}
    {I J : X.IdealSheafData}
    (h : ∀ x : X, ∃ (Z : Scheme.{u}) (f : Z ⟶ X),
      IsOpenImmersion f ∧ x ∈ Set.range f ∧ I.comap f = J.comap f) : I = J := by
  classical
  choose Z f hOpen hRange hEq using h
  let _ : ∀ x, IsOpenImmersion (f x) := hOpen
  apply ext_of_comap_iSup_opensRange_eq_top f _ hEq
  apply top_unique
  intro x _
  exact Opens.mem_iSup.mpr ⟨x,Scheme.Hom.mem_opensRange.mpr (hRange x)⟩

variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {V : Cover Y s} {W : Ten → Fin 2 → PowerSeries K}
variable [CharZero K] [IsAlgClosed K]
variable {t : central e ⟶ Surface W}

open TopologicalSpace

theorem alpha_actual_second_total_coefficient_ideal_product
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    [Flat (family W)] :
    (alphaActualSecondOldLift a h).ker * alphaActualSecondExceptionalIdeal V t =
      t.ker.comap (alphaActualSecondProjection V t) := by
  classical
  let J := alphaActualSecondCenter V t
  let π := alphaActualSecondProjection V t
  let i := alphaActualSecondOldLift a h
  let C := t.ker.comap π
  let E := alphaActualSecondExceptionalIdeal V t
  let _ : IsClosedImmersion t := alpha_actual_old_fibre_closed h
  let _ : IsClosedImmersion i := alpha_actual_old_lift_closed a h
  have hi : i ≫ π = t := alpha_actual_old_lift_over_first a h
  have hCX : C ≤ i.ker := by
    change t.ker.comap π ≤ i.ker
    apply (congrArg (fun u : central e ⟶ Surface W => u.ker.comap π) hi).ge.trans
    rw [Scheme.Hom.ker_comp]
    exact comap_map_le _ _
  have hCE : C ≤ E := comap_mono π
    (Scheme.Hom.le_ker_comp (FiberEquation.center V).subschemeι t)
  have hT : (t.ker.support : Set (Surface W)) = Set.range t := by
    rw [Scheme.Hom.support_ker,t.isClosedEmbedding.isClosed_range.closure_eq]
  apply ideal_eq_of_actual_open_neighborhoods
  intro y
  by_cases hy : π y ∈ Set.range t
  · obtain ⟨x,hx⟩ := hy
    obtain ⟨U,hU,g,hp,_,hreg⟩ := alpha_actual_second_regular_pair_every_old_point a h x
    let _ : IsOpenImmersion (J.blowupChart U.property) :=
      MorphismProperty.of_isPullback (J.isPullback_blowupChart U.property) (inferInstance : IsOpenImmersion U.val.ι)
    have hY : y ∈ (J.blowupChart U.property).opensRange := by
      rw [J.opensRange_blowupChart U.property]
      change π y ∈ U.val
      exact hx ▸ hU
    obtain ⟨z,hz⟩ := Scheme.Hom.mem_opensRange.mp hY
    let τ := alphaActualTau W U
    let s : Fin 2 → Γ(Surface W,U.val) := ![τ,g]
    have hs : Ideal.span (Set.range s) = J.ideal U := by
      change Ideal.span (Set.range ![τ,g]) = J.ideal U
      rw [Matrix.range_cons_cons_empty]
      exact hp.symm
    have hCover := TauCeti.AlgebraicGeometry.iSup_opensRange_affineBlowupι hs
    have hzCover := hCover.ge (Opens.mem_top z)
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hzCover
    fin_cases j
    · let hτ : τ ∈ J.ideal U := (congrArg (fun L => alphaActualTau W U ∈ L) hp).mpr (Ideal.subset_span (Set.mem_insert _ _))
      let b := alphaSecondChartArrow V t U τ hτ
      obtain ⟨w,hw⟩ := Scheme.Hom.mem_opensRange.mp hj
      change TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away τ) hτ w = z at hw
      have hOpen : IsOpenImmersion b := alpha_actual_second_chart_open U τ hτ
      have hPoint : y ∈ Set.range b := by
        refine ⟨w,?_⟩
        change J.blowupChart U.property (TauCeti.AlgebraicGeometry.affineBlowupι
          (Localization.Away τ) hτ w) = y
        rw [hw,hz]
      refine ⟨_,b,hOpen,hPoint,?_⟩
      rw [comap_mul]
      exact alpha_actual_second_tau_chart_component_product a h U hτ
    · let hg : g ∈ J.ideal U := (congrArg (fun L => g ∈ L) hp).mpr (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      let b := alphaSecondChartArrow V t U g hg
      obtain ⟨w,hw⟩ := Scheme.Hom.mem_opensRange.mp hj
      change TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away g) hg w = z at hw
      have hOpen : IsOpenImmersion b := alpha_actual_second_chart_open U g hg
      have hPoint : y ∈ Set.range b := by
        refine ⟨w,?_⟩
        change J.blowupChart U.property (TauCeti.AlgebraicGeometry.affineBlowupι
          (Localization.Away g) hg w) = y
        rw [hw,hz]
      refine ⟨_,b,hOpen,hPoint,?_⟩
      rw [comap_mul]
      exact alpha_actual_second_g_chart_component_product a h U g hp hreg
  · let O : (AlphaActualSecond V t).Opens := C.support.compl
    let j := O.ι
    have hY : y ∈ O := by
      change y ∉ C.support
      rw [Scheme.IdealSheafData.support_comap]
      change π y ∉ t.ker.support
      exact fun hmem => hy (hT.le hmem)
    have hC : C.comap j = ⊤ := (comap_eq_top_iff C j).mpr
      ((congrArg (fun U => j ⁻¹ᵁ U) (Scheme.Opens.opensRange_ι O).symm).trans
        (Scheme.Hom.preimage_opensRange j))
    have hX : i.ker.comap j = ⊤ := le_antisymm le_top (hC.ge.trans (comap_mono j hCX))
    have hE : E.comap j = ⊤ := le_antisymm le_top (hC.ge.trans (comap_mono j hCE))
    refine ⟨_,j,inferInstance,⟨⟨y,hY⟩,rfl⟩,?_⟩
    rw [comap_mul,hX,hE,hC,← one_eq_top,one_mul]

end
end EPI.Incidence.Coble.ActualSecondGeometry
