import EPIAlphaOriginalSecondNativeOldRatioFactor

/-! The old ratio quotient is the full scheme-theoretic preimage of
the actual old strict component in the actual g-direction native
chart. Both original arrows are preserved via the open immersion
universal property. -/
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
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {V : Cover Y s} {W : Ten → Fin 2 → PowerSeries K}
variable [CharZero K] [IsAlgClosed K]
variable {t : central e ⟶ Surface W}

theorem alpha_actual_second_native_old_ratio_cartesian
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (U : (Surface W).affineOpens) (g : Γ(Surface W,U.val))
    (hg : g ∈ (alphaActualSecondCenter V t).ideal U)
    (f : AlphaSecondChartRing V t U g →+* Γ(central e,(alphaActualOldOpen h U).val))
    (hf : ∀ x : Γ(Surface W,U.val), f (algebraMap Γ(Surface W,U.val)
      (AlphaSecondChartRing V t U g) x) = alphaActualReduction h U x) :
    IsPullback (Spec.map (CommRingCat.ofHom f)) (alphaActualOldOpen h U).property.fromSpec
      (alphaSecondChartArrow V t U g hg) (alphaActualSecondOldLift a h) := by
  let J := alphaActualSecondCenter V t
  let π := alphaActualSecondProjection V t
  let i := alphaActualSecondOldLift a h
  let b := alphaSecondChartArrow V t U g hg
  let Uold := alphaActualOldOpen h U
  let k := Uold.property.fromSpec
  let c := Spec.map (CommRingCat.ofHom f)
  let ψ := Spec.map (CommRingCat.ofHom
    (algebraMap Γ(Surface W,U.val) (AlphaSecondChartRing V t U g)))
  let _ : IsOpenImmersion k := IsAffineOpen.isOpenImmersion_fromSpec Uold.property
  let _ : IsOpenImmersion b := alpha_actual_second_chart_open U g hg
  have he : c ≫ b = k ≫ i := alpha_actual_second_native_old_ratio_factor a h U g hg f hf
  have hb : b ≫ π = ψ ≫ U.property.fromSpec :=
    alpha_actual_second_chart_over_affine U g hg
  have hi : i ≫ π = t := alpha_actual_old_lift_over_first a h
  refine IsPullback.mk' he ?_ ?_
  · intro T r s hr hs
    exact (cancel_mono k).mp hs
  · intro T r s e
    have hu : s ≫ t = (r ≫ ψ) ≫ U.property.fromSpec := by
      calc
        s ≫ t = s ≫ (i ≫ π) := congrArg (fun z => s ≫ z) hi.symm
        _ = (s ≫ i) ≫ π := (Category.assoc _ _ _).symm
        _ = (r ≫ b) ≫ π := congrArg (fun z => z ≫ π) e.symm
        _ = r ≫ (b ≫ π) := Category.assoc _ _ _
        _ = r ≫ (ψ ≫ U.property.fromSpec) := congrArg (fun z => r ≫ z) hb
        _ = _ := (Category.assoc _ _ _).symm
    have hs : Set.range s ⊆ Set.range k := by
      change Set.range s ⊆ Set.range Uold.property.fromSpec
      rw [Uold.property.range_fromSpec]
      rintro _ ⟨x,rfl⟩
      change t (s x) ∈ U.val
      have hx := congrArg (fun z : T ⟶ Surface W => z x) hu
      change t (s x) = U.property.fromSpec ((r ≫ ψ) x) at hx
      have hmem : U.property.fromSpec ((r ≫ ψ) x) ∈ U.val := by
        exact U.property.range_fromSpec.le (Set.mem_range_self ((r ≫ ψ) x))
      exact hx.symm ▸ hmem
    let d := IsOpenImmersion.lift k s hs
    have hd : d ≫ k = s := IsOpenImmersion.lift_fac _ _ _
    have hdc : d ≫ c = r := by
      apply (cancel_mono b).mp
      calc
        (d ≫ c) ≫ b = d ≫ (c ≫ b) := Category.assoc _ _ _
        _ = d ≫ (k ≫ i) := congrArg (fun z => d ≫ z) he
        _ = (d ≫ k) ≫ i := (Category.assoc _ _ _).symm
        _ = s ≫ i := congrArg (fun z => z ≫ i) hd
        _ = r ≫ b := e.symm
    exact ⟨d,hdc,hd⟩

theorem alpha_actual_second_native_old_ideal
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (U : (Surface W).affineOpens) (g : Γ(Surface W,U.val))
    (hp : (alphaActualSecondCenter V t).ideal U = Ideal.span
      (insert (alphaActualTau W U) (Set.singleton g)))
    (hr : ∀ x : Γ(Surface W,U.val), g*x ∈ Ideal.span (Set.singleton (alphaActualTau W U)) →
      x ∈ Ideal.span (Set.singleton (alphaActualTau W U))) :
    let J := (alphaActualSecondCenter V t).ideal U
    let hτ : alphaActualTau W U ∈ J := (congrArg (fun L => alphaActualTau W U ∈ L) hp).mpr (Ideal.subset_span (Set.mem_insert _ _))
    let hg : g ∈ J := (congrArg (fun L => g ∈ L) hp).mpr (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    let B := CommRingCat.of (AlphaSecondChartRing V t U g)
    (alphaActualSecondOldLift a h).ker.comap (alphaSecondChartArrow V t U g hg) =
      ofIdealTop ((Ideal.span (Set.singleton (alphaSecondRatio V t U g (alphaActualTau W U) hτ))).map
        (Scheme.ΓSpecIso B).inv.hom) := by
  let J := (alphaActualSecondCenter V t).ideal U
  let hτ : alphaActualTau W U ∈ J := (congrArg (fun L => alphaActualTau W U ∈ L) hp).mpr (Ideal.subset_span (Set.mem_insert _ _))
  let hg : g ∈ J := (congrArg (fun L => g ∈ L) hp).mpr (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let B := CommRingCat.of (AlphaSecondChartRing V t U g)
  let i := alphaActualSecondOldLift a h
  let b := alphaSecondChartArrow V t U g hg
  let _ : IsClosedImmersion i := alpha_actual_old_lift_closed a h
  obtain ⟨f,_,hf,hcoef⟩ := alpha_actual_second_ratio_quotient_old h U g hp hr
  let c := Spec.map (CommRingCat.ofHom f)
  have H := alpha_actual_second_native_old_ratio_cartesian a h U g hg f hcoef
  have hker : c.ker = (pullback.fst b i).ker :=
    (congrArg (fun z => z.ker) H.isoPullback_hom_fst.symm).trans
      (Scheme.Hom.ker_comp_of_isIso H.isoPullback.hom _)
  exact (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion i b).symm.trans
    (hker.symm.trans ((Scheme.Hom.ker_Spec_map (CommRingCat.ofHom f)).trans
      (congrArg (fun I : Ideal B => ofIdealTop (I.map (Scheme.ΓSpecIso B).inv.hom)) hf)))

end
end EPI.Incidence.Coble.ActualSecondGeometry
