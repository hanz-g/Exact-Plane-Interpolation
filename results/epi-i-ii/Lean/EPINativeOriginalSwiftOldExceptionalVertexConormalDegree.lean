import EPINativeOriginalSwiftOldConormalComponent
import EPINativeActualOldExceptionalConormalDegree

/-! Every actual noncentral old fast vertex (the nine original
exceptional components in the 16/6 circuits) has strict conormal
degree one. Use the literal original branch isolation and its own
marked direction line, not a guessed numerical multidegree. -/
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

open EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.OldNodes (position)
open TauCeti.AlgebraicGeometry (LineBundleClass)

theorem actual_swift_old_exceptional_vertex_conormal_degree
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (o : Old a h) (i : Fin 9) :
    let _ : (ProjCoordinates.space K 1).Over (Spec (.of K)) := ⟨ProjCoordinates.ground K 1⟩
    ((InvertibleSheaf.pullback (swiftPiece a h (OldNodes.position (some i)))).obj
      (actual_swift_strict_cartier a h).toInvertibleSheaf).eulerDegree K = 1 := by
  intro overP
  let P := ProjCoordinates.space K 1
  let : P.Over (Spec (.of K)) := overP
  let j := OldNodes.position (some i)
  have hj : j ≠ 0 := by
    change OldNodes.position (some i) ≠ 0
    rw [OldNodes.at_later]
    exact FastCurve.index_ne i
  let hB := actual_swift_old_branch_cartier a h j
  let hE := (ExceptionalWeight.one_component h.apart j).isEffectiveCartier
  have hEq : branch e j = ExceptionalWeight.point (specialList e) j := by
    unfold branch
    rw [ite_eq_right hj]
  have hClass : mk hB.toInvertibleSheaf = mk hE.toInvertibleSheaf :=
    mk_toInvertibleSheaf_congr hB hE hEq
  have hParam : parametrization h.apart j = MarkLine.directionMap h.apart (chooseAll h.apart) j := by
    unfold parametrization
    rw [ite_eq_right hj]
  have hDeg : eulerDegree K (LineBundleClass.pullback (parametrization h.apart j)
      (mk hB.toInvertibleSheaf)) = 1 := by
    rw [hClass, hParam, pullback_mk, eulerDegree_mk]
    exact actual_original_old_exceptional_direction_degree h.apart j
  obtain ⟨u⟩ := actual_swift_old_conormal_component_iso a h o j
  change ((InvertibleSheaf.pullback (swiftPiece a h j)).obj
      (actual_swift_strict_cartier a h).toInvertibleSheaf).eulerDegree K = 1
  calc
    _ = ((InvertibleSheaf.pullback (parametrization h.apart j)).obj
      hB.toInvertibleSheaf).eulerDegree K := InvertibleSheaf.eulerDegree_congr K u
    _ = eulerDegree K (LineBundleClass.pullback (parametrization h.apart j)
      (mk hB.toInvertibleSheaf)) := by rw [pullback_mk, eulerDegree_mk]
    _ = 1 := hDeg

end
end EPI.Incidence.Coble.ModifiedCentre
