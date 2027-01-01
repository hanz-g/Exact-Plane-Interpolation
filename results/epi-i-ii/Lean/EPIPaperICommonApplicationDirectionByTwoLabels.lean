import EPIPaperICommonApplicationDirectionBesideMarks

/-! Every old section away from the marked nodes determines a unique nonzero scalar in the prescribed order of the two branches. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies (SpecOf)
open EPI.Incidence.Coble.ProjCoordinates (space ground)
open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.Incidence.Coble.MarkLine (linear rationalAt valueAt)
open EPI.Incidence.Coble.PlaneBlowup (ray ray_eq ray_rev)
open EPI.Incidence.Image
open Scheme.IdealSheafData
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {P : SpecOf K ⟶ space K 1}
    {b : SpecOf K ⟶ SpecOf (Polynomial K)}
variable {U V w : Fin 2 → K}
open scoped Matrix

theorem labelled_independent (d : wedge U V ≠ 0)
    {x y : K} (e : P.ker = linear (labelledVector U V x))
    (f : P.ker = linear (labelledVector U V y)) : x = y := by
  by_contra k
  have r : wedge (labelledVector U V x) (labelledVector U V y) ≠ 0 := by
    convert mul_ne_zero (sub_ne_zero.mpr (Ne.symm k)) d using 1
    simp only [labelledVector,wedge,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have z := MarkLine.apart r
  rw [← e,← f,sup_idem] at z
  have t := P.comap_ker_self
  rw [z,comap_top] at t
  have a : Hypersurface.principal (1 : K) = ⊥ := (ModifiedCentre.unit_ideal isUnit_one).trans t
  exact one_ne_zero ((RulingPoint.principal_bot _).mp a)

theorem labelled_coordinate (h : P ≫ ground K 1 = 𝟙 _) {d : Bool → Fin 2 → K}
    (r : wedge (d false) (d true) ≠ 0) (f : ∀ b, P.ker ⊔ linear (d b) = ⊤) :
    ∃! x : K, x ≠ 0 ∧ P.ker = linear (labelledVector (d false) (d true) x) := by
  obtain ⟨w,e,t⟩ := direction_outside h d f
  let x := -wedge w (d false) / wedge w (d true)
  have k : P.ker = linear (labelledVector (d false) (d true) x) :=
    e.trans ((congrArg MarkLine.linear (labelled_decompose r (t true))).trans
      (linear_scale (labelled_wedge r x).2.2 (div_ne_zero (t true) r)))
  exact ⟨x,⟨div_ne_zero (neg_ne_zero.mpr (t false)) (t true),k⟩,fun _ l =>
    labelled_independent r l.2 k⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
