import EPIPaperICommonLatticeDegree
import EPIPaperIActualTangentCone
import EPIPaperIEulerTwoLines
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange

/-! The invertible ideal of each *actual old* exceptional curve has
degree one on that very curve and its original marked direction line.
Use the literal singleton weighted ideal in the original signed
Picard lattice and the exact native Cartier restriction theorem,
not a separately chosen P¹ or an assumed normal bundle degree. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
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
open MvPolynomial
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra Hartogs.over
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}

def actualOldExceptionalIdealClass (j : Ten) : Div :=
  (0, fun i ↦ if i = j then 1 else 0)

theorem actual_original_old_exceptional_signed_class
    (d : Separated (specialList e)) (j : Ten) :
    mk (ExceptionalWeight.one_component d j).isEffectiveCartier.toInvertibleSheaf =
      Lattice.signed (by let _ := charZero_of_injective_ringHom e.injective;exact sites_injective e) (actualOldExceptionalIdealClass j) := by
  let _ := charZero_of_injective_ringHom e.injective
  classical
  let D := actualOldExceptionalIdealClass j
  have hD : Nonnegative D := by
    constructor
    · exact le_rfl
    · intro i
      change 0 ≤ (if i = j then (1 : ℤ) else 0)
      split <;> norm_num
  have hWeight : ExceptionalWeight.weight (specialList e) (ordersOf D) =
      ExceptionalWeight.point (specialList e) j := by
    rw [ExceptionalWeight.weight, Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [ordersOf, D, actualOldExceptionalIdealClass]
    · intro i _ hi
      simp [ordersOf, D, actualOldExceptionalIdealClass, hi]
  have hTotal : mk (total (site (point e)) 0) = 1 := by
    unfold total
    rw [← LineBundleClass.pullback_mk, Lattice.plane_power]
    simp
  rw [Lattice.signed_of_nonneg (sites_injective e) hD]
  change mk (ExceptionalWeight.one_component d j).isEffectiveCartier.toInvertibleSheaf =
    (show LineBundleClass (Surface (specialList e)) from mk (total (site (point e)) 0)) *
      mk (ExceptionalWeight.cartier d (ordersOf D)).toInvertibleSheaf
  have h0 : (show LineBundleClass (Surface (specialList e)) from mk (total (site (point e)) 0)) = 1 := hTotal
  rw [h0, one_mul]
  exact mk_toInvertibleSheaf_congr (ExceptionalWeight.one_component d j).isEffectiveCartier
    (ExceptionalWeight.cartier d (ordersOf D)) hWeight.symm

theorem actual_original_old_exceptional_own_degree
    (d : Separated (specialList e)) (j : Ten) :
    let I := ExceptionalWeight.point (specialList e) j
    let _ : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ family (specialList e)⟩
    ((InvertibleSheaf.pullback I.subschemeι).obj
      (ExceptionalWeight.one_component d j).isEffectiveCartier.toInvertibleSheaf).eulerDegree K = 1 := by
  let _ := charZero_of_injective_ringHom e.injective
  intro I overI
  let : I.subscheme.Over (Spec (.of K)) := overI
  let hI := (ExceptionalWeight.one_component d j).isEffectiveCartier
  let E : I.subscheme ≅ projectiveLine K :=
    (MarkLine.projective d (chooseAll d) j).symm ≪≫ CurveEuler.standard K
  let : IsIntegral I.subscheme := IsIntegral.of_isIso E.inv
  let : (central e).IsProjectiveOver K := CentreCohomology.projective (specialList e)
  have hd := hI.topologicalKrullDim_subscheme_le (d:=1)
    (CentreCohomology.dimension d).le
  have hcmp := classIntersectionNumber_inv_mk_toInvertibleSheaf K I hI hd (mk hI.toInvertibleSheaf)
  unfold LineBundleClass.intersectionNumber at hcmp
  rw [LineBundleClass.pullback_mk,
    LineBundleClass.eulerDegree_mk] at hcmp
  have ca : (mk hI.toInvertibleSheaf)⁻¹ =
      Lattice.signed (sites_injective e) (-actualOldExceptionalIdealClass j) := by
    rw [Lattice.signed_neg]
    exact congrArg (fun y : LineBundleClass (Surface (specialList e)) => y⁻¹)
      (actual_original_old_exceptional_signed_class d j)
  rw [ca,actual_original_old_exceptional_signed_class d j] at hcmp
  have hPair : pair (-actualOldExceptionalIdealClass j) (actualOldExceptionalIdealClass j) = 1 := by
    classical
    rw [pair_neg]
    change -(0 * 0 - ∑ i : Ten,
      (if i = j then (1 : ℤ) else 0) * (if i = j then 1 else 0)) = 1
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro i _ hi
      simp [hi]
  exact hcmp.symm.trans ((Lattice.signed_intersection (sites_injective e)
    (-actualOldExceptionalIdealClass j) (actualOldExceptionalIdealClass j)).trans hPair)

theorem actual_original_old_exceptional_direction_degree
    (d : Separated (specialList e)) (j : Ten) :
    let _ : (ProjCoordinates.space K 1).Over (Spec (.of K)) := ⟨ProjCoordinates.ground K 1⟩
    ((InvertibleSheaf.pullback (MarkLine.directionMap d (chooseAll d) j)).obj
      (ExceptionalWeight.one_component d j).isEffectiveCartier.toInvertibleSheaf).eulerDegree K = 1 := by
  intro overP
  let P := ProjCoordinates.space K 1
  let : P.Over (Spec (.of K)) := overP
  let I := ExceptionalWeight.point (specialList e) j
  let : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ family (specialList e)⟩
  let E := MarkLine.projective d (chooseAll d) j
  let hI := (ExceptionalWeight.one_component d j).isEffectiveCartier
  have hg : E.hom ≫ I.subscheme ↘ Spec (.of K) = P ↘ Spec (.of K) :=
    MarkLine.ground d (chooseAll d) j
  rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk]
  change LineBundleClass.eulerDegree K (LineBundleClass.pullback (E.hom ≫ I.subschemeι)
    (mk hI.toInvertibleSheaf)) = 1
  rw [← LineBundleClass.pullback_comp,
    LineBundleClass.eulerDegree_pullback_of_isIso (k:=K) E.hom hg,
    LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
  exact actual_original_old_exceptional_own_degree d j

end
end EPI.Incidence.Coble.ActualSecondGeometry
