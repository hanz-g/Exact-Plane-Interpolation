import EPINativeActualOldExceptionalConormalDegree

/-! Compute every signed degree on every original exceptional direction using the Cartier inclusion. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.SectionCurve (Oplus total strictClass)
open EPI.Incidence.Coble.Hartogs EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.MarkLine
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPI.Incidence.Coble.ActualSecondGeometry
open MvPolynomial
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra Hartogs.over
universe u
variable {K : Type u} [Field K] [CharZero K]
variable {e : FieldOfDefinition →+* K}

theorem signed_direction (d : Separated (specialList e)) (j : Ten) (D : Div) :
    let _ : (ProjCoordinates.space K 1).Over (Spec (.of K)) := ⟨ProjCoordinates.ground K 1⟩
    LineBundleClass.eulerDegree K
      (LineBundleClass.pullback (MarkLine.directionMap d (chooseAll d) j)
        (Lattice.signed (sites_injective e) D)) = D.2 j := by
  intro overP
  let P := ProjCoordinates.space K 1
  let : P.Over (Spec (.of K)) := overP
  let I := ExceptionalWeight.point (specialList e) j
  let : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ family (specialList e)⟩
  let E := MarkLine.projective d (chooseAll d) j
  let hI := (ExceptionalWeight.one_component d j).isEffectiveCartier
  have hg : E.hom ≫ I.subscheme ↘ Spec (.of K) = P ↘ Spec (.of K) :=
    MarkLine.ground d (chooseAll d) j
  let A : I.subscheme ≅ projectiveLine K := E.symm ≪≫ CurveEuler.standard K
  let : IsIntegral I.subscheme := IsIntegral.of_isIso A.inv
  let : (BlowBase.central e).IsProjectiveOver K := CentreCohomology.projective (specialList e)
  have hd := hI.topologicalKrullDim_subscheme_le (d:=1) (CentreCohomology.dimension d).le
  have hcmp := classIntersectionNumber_inv_mk_toInvertibleSheaf K I hI hd
    (Lattice.signed (sites_injective e) D)
  unfold LineBundleClass.intersectionNumber at hcmp
  have ca : (mk hI.toInvertibleSheaf)⁻¹ =
      Lattice.signed (sites_injective e) (-actualOldExceptionalIdealClass j) := by
    rw [Lattice.signed_neg]
    exact congrArg (fun y : LineBundleClass (Surface (specialList e)) => y⁻¹)
      (actual_original_old_exceptional_signed_class d j)
  rw [ca] at hcmp
  change LineBundleClass.eulerDegree K (LineBundleClass.pullback (E.hom ≫ I.subschemeι)
    (Lattice.signed (sites_injective e) D)) = _
  refine (congrArg (LineBundleClass.eulerDegree K) (LineBundleClass.pullback_comp E.hom I.subschemeι
    (Lattice.signed (sites_injective e) D)).symm).trans ?_
  refine (LineBundleClass.eulerDegree_pullback_of_isIso (k:=K) E.hom hg _).trans ?_
  refine hcmp.symm.trans ((Lattice.signed_intersection (sites_injective e)
    (-actualOldExceptionalIdealClass j) D).trans ?_)
  rw [pair_neg]
  change -(0 * D.1 - ∑ i : Ten, (if i = j then (1 : ℤ) else 0) * D.2 i) = D.2 j
  simp

end
end EPI.Incidence.Coble.TwoWeights.Applications
