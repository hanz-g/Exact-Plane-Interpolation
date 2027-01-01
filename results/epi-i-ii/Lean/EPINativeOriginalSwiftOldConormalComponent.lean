import EPINativeOriginalSwiftModelConormal
import EPIPaperIOldComponents

/-! Conormal restriction on every literal old component of the original
fast curve. The exact old divisor is a disjoint product of its branch
ideals, so all but the chosen branch become trivial in the pullback.
No numerical normal-degree or generic fiber assumptions are substituted. -/
namespace EPI.Incidence.Coble.ModifiedCentre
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
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.ExceptionalWeight
attribute [local instance 2100] Field.toCommRing
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.Incidence.Coble.SpecialUnion (swiftPiece parametrization param_kernel)
variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem actual_swift_old_branch_cartier
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) (j : Ten) : (branch e j).IsEffectiveCartier := by
  unfold branch
  split
  · exact a.central.line
  exact (ExceptionalWeight.one_component h.apart j).isEffectiveCartier

theorem actual_swift_old_conormal_component_iso
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) (o : Old a h) (j : Ten) :
    Nonempty
      (((InvertibleSheaf.pullback (swiftPiece a h j)).obj
        (actual_swift_strict_cartier a h).toInvertibleSheaf).obj ≅
      ((InvertibleSheaf.pullback (parametrization h.apart j)).obj
        (actual_swift_old_branch_cartier a h j).toInvertibleSheaf).obj) := by
  let b := parametrization h.apart j
  let rest := ∏ i ∈ (Finset.univ : Finset Ten).erase j, branch e i
  have hA := actual_swift_old_branch_cartier a h j
  have hRest : rest.IsEffectiveCartier :=
    TauCeti.isEffectiveCartier_prod (fun i _ ↦ actual_swift_old_branch_cartier a h i)
  have hProdEq : (swiftStrict V t).comap (alphaActualSecondOldLift a h) = branch e j * rest := by
    rw [o.1, ← product_branches, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hOldCartier : ((swiftStrict V t).comap (alphaActualSecondOldLift a h)).IsEffectiveCartier :=
    hProdEq.symm ▸ TauCeti.isEffectiveCartier_mul hA hRest
  have hOldClass := (actual_swift_strict_cartier a h).pullback_mk_toInvertibleSheaf
    (g:=alphaActualSecondOldLift a h) hOldCartier
  have hProdClass :
      mk hOldCartier.toInvertibleSheaf = mk hA.toInvertibleSheaf * mk hRest.toInvertibleSheaf :=
    (mk_toInvertibleSheaf_congr hOldCartier (TauCeti.isEffectiveCartier_mul hA hRest) hProdEq).trans
      (mk_toInvertibleSheaf_mul hA hRest)
  have hOff : rest.comap b = ⊤ := by
    change (∏ i ∈ (Finset.univ : Finset Ten).erase j, branch e i).comap b = ⊤
    rw [← one_eq_top, comap_prod]
    apply Finset.prod_eq_one
    intro i hi
    rw [one_eq_top, comap_eq_top_iff]
    apply top_unique
    intro x _
    change b x ∉ (branch e i).support
    intro hx
    have hB : b x ∈ (branch e j).support := by
      rw [← param_kernel h.apart j]
      exact Scheme.Hom.range_subset_ker_support b (Set.mem_range_self x)
    have hd := disjoint_iff.mp (disjoint_branches h.apart (Finset.ne_of_mem_erase hi).symm)
    have hBoth : b x ∈ (branch e j).support ⊓ (branch e i).support := ⟨hB,hx⟩
    rw [hd] at hBoth
    exact hBoth
  have hRestPull : (rest.comap b).IsEffectiveCartier := hOff.symm ▸ isEffectiveCartier_top _
  have hRestClass : TauCeti.AlgebraicGeometry.LineBundleClass.pullback b
      (mk hRest.toInvertibleSheaf) = 1 :=
    (hRest.pullback_mk_toInvertibleSheaf (g:=b) hRestPull).trans
      ((mk_toInvertibleSheaf_congr hRestPull (isEffectiveCartier_top _) hOff).trans
        mk_toInvertibleSheaf_top)
  apply mk_eq_mk_iff.mp
  calc
    mk ((InvertibleSheaf.pullback (swiftPiece a h j)).obj
      (actual_swift_strict_cartier a h).toInvertibleSheaf) =
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback (b ≫ alphaActualSecondOldLift a h)
        (mk (actual_swift_strict_cartier a h).toInvertibleSheaf) := (pullback_mk _ _).symm
    _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback b
      (TauCeti.AlgebraicGeometry.LineBundleClass.pullback (alphaActualSecondOldLift a h)
        (mk (actual_swift_strict_cartier a h).toInvertibleSheaf)) :=
      (pullback_comp _ _ _).symm
    _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback b (mk hOldCartier.toInvertibleSheaf) :=
      congrArg (TauCeti.AlgebraicGeometry.LineBundleClass.pullback b) hOldClass
    _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback b
      (mk hA.toInvertibleSheaf * mk hRest.toInvertibleSheaf) :=
      congrArg (TauCeti.AlgebraicGeometry.LineBundleClass.pullback b) hProdClass
    _ = _ := by rw [pullback_mul, hRestClass, mul_one, pullback_mk]

end
end EPI.Incidence.Coble.ModifiedCentre
