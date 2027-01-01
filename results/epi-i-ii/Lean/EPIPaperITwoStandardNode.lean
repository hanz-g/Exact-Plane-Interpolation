import EPIPaperITwoStraighten

/-! A single fixed split node ring for all twenty-four points, with no choice of residue field identifications. -/
namespace EPI.Incidence.Coble.TwoBranches
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
open MvPolynomial
variable {R : Type u} [CommRing R]

abbrev Node (K : Type u) [Field K] := ↥(patch (residue0 K) (residue0 K))

def straighten {A B : Type u} [CommRing A] [CommRing B] (l : A →+* K) (r : B →+* K)
    (e : A ≃+* Disk K) (f : B ≃+* Disk K)
    (u : ∀ x, residue0 K (e x) = l x) (v : ∀ y, residue0 K (f y) = r y) :
    ↥(patch l r) ≃+* Node K where
  toFun z := ⟨(e z.val.1, f z.val.2),(u _).trans (z.property.trans (v _).symm)⟩
  invFun z := ⟨(e.symm z.val.1,f.symm z.val.2), by
    change l (e.symm _) = r (f.symm _)
    rw [← u,← v,e.apply_symm_apply,f.apply_symm_apply]
    exact z.property⟩
  left_inv z := Subtype.ext (Prod.ext (e.symm_apply_apply _) (f.symm_apply_apply _))
  right_inv z := Subtype.ext (Prod.ext (e.apply_symm_apply _) (f.apply_symm_apply _))
  map_mul' x y := Subtype.ext (Prod.ext (map_mul e _ _) (map_mul f _ _))
  map_add' x y := Subtype.ext (Prod.ext (map_add e _ _) (map_add f _ _))

theorem OrdinaryStalk.standard [IsAlgClosed K] (h : OrdinaryStalk K R) :
    Nonempty (R ≃+* Node K) := by
  obtain ⟨y,z,l,r,c,d,hl,hr,⟨t⟩⟩ := h
  obtain ⟨e,u⟩ := normalize_line y c l hl
  obtain ⟨f,v⟩ := normalize_line z d r hr
  exact ⟨t.trans (straighten l r e f u v)⟩

end
end EPI.Incidence.Coble.TwoBranches
