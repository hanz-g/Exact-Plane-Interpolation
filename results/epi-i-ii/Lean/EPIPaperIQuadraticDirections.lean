import EPIPaperIActualExceptionalLine

/-! A binary quadratic with two distinct known roots cuts out the product of their linear ideals, over the ground field without base change. -/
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

variable {P : Bin K} {u w : Fin 2 → K}
abbrev linear (u : Fin 2 → K) := Hypersurface.ideal (Image.linear_vanish u)

theorem quadratic (l : P.IsHomogeneous 2) (r : P ≠ 0)
    (a : eval u P = 0) (b : eval w P = 0) (c : wedge u w ≠ 0) :
    ∃ k : K, k ≠ 0 ∧ P = vanishAt w * (vanishAt u * C k) := by
  have f : u ≠ 0 := fun t => c (by simp [wedge,t])
  have g : w ≠ 0 := fun t => c (by simp [wedge,t])
  obtain ⟨q,h,e⟩ := Torsion.point_factor (d:=1) (Function.ne_iff.mp g) l b
  rw [← e,map_mul,vanishing] at a
  obtain ⟨p,s,y⟩ := Torsion.point_factor (d:=0) (Function.ne_iff.mp f) h
    ((mul_eq_zero.mp a).resolve_left c)
  refine ⟨p.coeff 0,?_,by rw [← e,← y,← Image.constant s]⟩
  intro z
  exact r (by rw [← e,← y,Image.constant s,z,map_zero,mul_zero,mul_zero])

theorem split (l : P.IsHomogeneous 2) (r : P ≠ 0)
    (a : eval u P = 0) (b : eval w P = 0) (c : wedge u w ≠ 0) :
    Hypersurface.ideal l = linear u * linear w := by
  obtain ⟨k,n,e⟩ := quadratic l r a b c
  symm
  apply Hypersurface.unique
  intro i
  rw [comap_mul,linear,linear,Hypersurface.restrict,Hypersurface.restrict]
  unfold Hypersurface.localIdeal Hypersurface.equation
  rw [← ExceptionalWeight.product,e,map_mul,map_mul]
  apply Hypersurface.same (IsUnit.map (ProjCoordinates.dehom K i)
    (IsUnit.map C (isUnit_iff_ne_zero.mpr n)))
  ac_rfl

end
end EPI.Incidence.Coble.MarkLine
