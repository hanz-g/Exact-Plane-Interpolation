import EPIPaperIActualOriginalGentlePrimitiveComponentZeros
import EPIPaperIEulerSquare
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! The full schematic zero fibre of the actual original primitive conormal is the old rational zero, with no additional bridge component or infinitesimal seam contribution. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict Old)
open EPI.Incidence.Coble.RulingPoint (Diagram)
open EPI.Incidence.Coble.SpecialUnion (oldIdeal special gentlePiece gentleBridge)
open EPI.Incidence.Coble.Thickness (diskMap)
attribute [local instance] CurveEuler.groundOver
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]

variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}

variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}

open EPI.Incidence.Coble.OldNodes (CopiesOf inj star)
open EPI.Incidence.Coble.ModifiedCentre (seam)

theorem actual_original_gentle_central_zero_scheme
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (c : Thickness.Family (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t))
    (z : Γ((actualOriginalGentleConormalBundle a h).obj,⊤))
    (hz : (actualGentleCentralToTotal V t).pullbackSections
      (actualOriginalGentleConormalBundle a h).obj ⊤ z ≠ 0) :
    let F := gentleStrict V t ⊔ SpecialUnion.special V t
    let M := actualOriginalGentleConormalBundle a h
    let J := (M.zeroIdealSheaf z).comap (actualGentleCentralToTotal V t)
    let u := actualGentleCentralOld o
    (J.comap u).map u = J ∧ IsIso (J.subschemeι ≫ F.subscheme ↘ Spec (.of K)) := by
  intro F M J u
  let w := actualGentleCentralBridge o g
  let j := actualGentleCentralToTotal V t
  let I := M.zeroIdealSheaf z
  obtain ⟨ho,hb,huC,hwC,hcov⟩ := actual_original_gentle_central_factors o g
  have := huC
  have := hwC
  obtain ⟨_,_,_,_,_,_,_,_,_,hOld,hBridge⟩ :=
    actual_original_gentle_primitive_component_zeros o m g c z hz
  have hJw : J.comap w = ⊤ := by
    change (I.comap j).comap w = ⊤
    rw [← comap_comp,hb,← M.zeroIdealSheaf_pullbackSections]
    exact hBridge
  have hwSup : J ⊔ w.ker = ⊤ := by
    have H := map_comap_of_isClosedImmersion J w
    rw [hJw,map_top] at H
    exact H.symm
  have hProd : u.ker * w.ker = (⊥ : F.subscheme.IdealSheafData) := by
    apply bot_unique
    have H : u.ker * w.ker ≤ u.ker ⊓ w.ker :=
      Scheme.IdealSheafData.le_def.mpr fun U => by
        change u.ker.ideal U * w.ker.ideal U ≤ u.ker.ideal U ⊓ w.ker.ideal U
        exact Ideal.mul_le_inf
    exact H.trans hcov.le
  have huJ : u.ker ≤ J := calc
    u.ker = u.ker * ⊤ := (mul_top _).symm
    _ = u.ker * (J ⊔ w.ker) := congrArg (fun D => u.ker * D) hwSup.symm
    _ = u.ker * J ⊔ u.ker * w.ker := Scheme.IdealSheafData.mul_inf _ _ _
    _ = u.ker * J := by rw [hProd,sup_bot_eq]
    _ ≤ J := Scheme.IdealSheafData.le_def.mpr fun U => by
      change u.ker.ideal U * J.ideal U ≤ J.ideal U
      exact Ideal.mul_le_right
  have hMap : (J.comap u).map u = J :=
    (map_comap_of_isClosedImmersion J u).trans (sup_eq_left.mpr huJ)
  have hOldIso : IsIso ((J.comap u).subschemeι ≫ ProjCoordinates.ground K 1) := by
    have eJ : J.comap u = ((InvertibleSheaf.pullback (actualOriginalGentleOldComponent o)).obj M).zeroIdealSheaf
        ((actualOriginalGentleOldComponent o).pullbackSections M.obj ⊤ z) := by
      change (I.comap j).comap u = _
      rw [← comap_comp,ho,← M.zeroIdealSheaf_pullbackSections]
    rw [eJ]
    exact hOld
  let k := (J.comap u).subschemeι ≫ u
  have hk : k.ker = J := hMap
  have hker : J.subschemeι.ker = k.ker :=
    J.ker_subschemeι.trans hk.symm
  let l := IsClosedImmersion.lift J.subschemeι k hker.le
  have hl : l ≫ J.subschemeι = k := IsClosedImmersion.lift_fac _ _ _
  have : IsIso l := IsClosedImmersion.isIso_lift _ _ hker
  have huf : u ≫ F.subschemeι = gentlePiece a h := IsClosedImmersion.lift_fac _ _ _
  have hug : u ≫ F.subscheme ↘ Spec (.of K) = ProjCoordinates.ground K 1 := by
    change u ≫ F.subschemeι ≫ (alphaActualSecondCenter V t).blowup ↘ Spec (.of K) = _
    rw [← Category.assoc,huf,gentlePiece,Category.assoc,CurveEuler.old_ground,
      SpecialUnion.direction,MarkLine.directionMap,Category.assoc,MarkLine.ground]
  have hh : l ≫ (J.subschemeι ≫ F.subscheme ↘ Spec (.of K)) =
      (J.comap u).subschemeι ≫ ProjCoordinates.ground K 1 := by
    rw [← Category.assoc,hl,show k = (J.comap u).subschemeι ≫ u from rfl,
      Category.assoc,hug]
  have : IsIso (l ≫ (J.subschemeι ≫ F.subscheme ↘ Spec (.of K))) := hh.symm ▸ hOldIso
  exact ⟨hMap,IsIso.of_isIso_comp_left l _⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
