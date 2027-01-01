import EPIPaperICommonApplicationOldDirectionRepresentative

/-! Use the two actual marked vectors as a basis. Only the scale is forgotten by the old direction point. -/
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

def labelledVector (U V : Fin 2 → K) (x : K) := U + x • V

theorem labelled_wedge (d : wedge U V ≠ 0) (x : K) :
    wedge (labelledVector U V x) V = wedge U V ∧
    wedge (labelledVector U V x) U = -(x * wedge U V) ∧ labelledVector U V x ≠ 0 := by
  have h : wedge (labelledVector U V x) V = wedge U V := by
    simp only [labelledVector,wedge,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨h,?_,fun t => d (h.symm.trans (by rw [t];simp [wedge]))⟩
  simp only [labelledVector,wedge,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem labelled_decompose (d : wedge U V ≠ 0)
    (k : wedge w V ≠ 0) :
    w = (wedge w V / wedge U V) • labelledVector U V (-wedge w U / wedge w V) := by
  funext i
  simp only [labelledVector,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  unfold wedge
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl|rfl <;> ring

theorem linear_scale (z : w ≠ 0) {t : K} (h : t ≠ 0) :
    linear (t • w) = linear w := by
  obtain ⟨i,r⟩ := Function.ne_iff.mp z
  have q : w i ≠ 0 := r
  have c : (t • w) i ≠ 0 := mul_ne_zero h q
  rw [MarkLine.section_ideal i c,MarkLine.section_ideal i q]
  simp only [Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ h]

end
end EPI.Incidence.Coble.TwoWeights.Applications
