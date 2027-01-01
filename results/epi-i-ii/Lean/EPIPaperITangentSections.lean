import EPIPaperILinearSection

/-! Nonparallel tangent directions give disjoint reduced sections on the projective line. This also fixes the value of each section in any allowed node window. -/
namespace EPI.Incidence.Coble.MarkLine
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

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing
variable {U : Ten → Fin 2 → K} {j : Ten}
variable (d : Separated U) (L : ProjectiveMarks.Window U j) (i : Fin 2)

open EPI.Incidence.Coble.ProjCoordinates (single single_X)
open EPI.Incidence.Coble.LineScheme (pull opposite)

open EPI.Incidence.Coble.ProjCoordinates (space inclusion coords dehom pivot free)
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Torsion
open EPI.PolynomialJet EPI.Leading
open EPI.Incidence.Coble.Hypersurface (principal)
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s}

variable {u w : Fin 2 → K}

open EPI.Incidence.Coble.FastContacts (Represents ray_cover)
variable {z : Fin 2 → K}

theorem represented (r : Represents u i z) : linear u = (rationalAt i (z 1)).ker := by
  obtain ⟨_,a,b,rfl⟩ := r
  have h : (a • ray i (z 1)) i ≠ 0 := by
    simpa only [Pi.smul_apply,smul_eq_mul,ray_eq,mul_one] using b
  rw [section_ideal i h,Pi.smul_apply,Pi.smul_apply,ray_rev,ray_eq,
    smul_eq_mul,smul_eq_mul,mul_one,mul_div_cancel_left₀ _ b]

theorem apart (h : wedge u w ≠ 0) : linear u ⊔ linear w = ⊤ := by
  obtain ⟨i,z,r⟩ := ray_cover (u:=u) (fun t => h (by rw [t];simp [wedge]))
  rw [sup_comm,represented i r,ModifiedCentre.misses_iff,evaluation]
  apply ModifiedCentre.unit_ideal
  apply isUnit_iff_ne_zero.mpr
  obtain ⟨_,a,_,rfl⟩ := r
  intro g
  apply h
  unfold wedge at *
  simp only [Pi.smul_apply,smul_eq_mul]
  linear_combination a * g

theorem reduced (n : u ≠ 0) :
    ∃ p : SpecOf K ⟶ space K 1, IsClosedImmersion p ∧
      p ≫ ProjCoordinates.ground K 1 = 𝟙 _ ∧ linear u = p.ker := by
  obtain ⟨i,z,r⟩ := ray_cover n
  exact ⟨rationalAt i (z 1),inferInstance,rational_base i _,represented i r⟩

end
end EPI.Incidence.Coble.MarkLine
