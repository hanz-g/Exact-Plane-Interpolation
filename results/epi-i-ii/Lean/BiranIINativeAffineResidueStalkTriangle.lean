import Mathlib.AlgebraicGeometry.ResidueField

/-! Actual affine residue arrow factors through the original local
spectrum with the canonical ring map, using the genuine native
residue-field isomorphism. This is the small exact geometric triangle
needed for generic curve degree readback, and is independent of the
large original closure theorem's dependent telescope. -/
namespace BiranII.NativeAffineResidueStalkTriangle
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem spec_residue_triangle_cancel {A B C D : CommRingCat.{u}}
    (v : A ⟶ B) (e : B ≅ C) (a : D ⟶ C) (t : Spec A ⟶ Spec D)
    (h : Spec.map e.inv ≫ Spec.map a = Spec.map v ≫ t) :
    Spec.map (v ≫ e.hom) ≫ t = Spec.map a := by
  calc
    _ = (Spec.map e.hom ≫ Spec.map v) ≫ t :=
      congrArg (fun w : Spec C ⟶ Spec A => w ≫ t) (Spec.map_comp v e.hom)
    _ = Spec.map e.hom ≫ (Spec.map v ≫ t) := Category.assoc _ _ _
    _ = Spec.map e.hom ≫ (Spec.map e.inv ≫ Spec.map a) :=
      congrArg (fun w : Spec B ⟶ Spec D => Spec.map e.hom ≫ w) h.symm
    _ = (Spec.map e.hom ≫ Spec.map e.inv) ≫ Spec.map a := (Category.assoc _ _ _).symm
    _ = Spec.map (e.inv ≫ e.hom) ≫ Spec.map a :=
      congrArg (fun w : Spec C ⟶ Spec C => w ≫ Spec.map a) (Spec.map_comp e.inv e.hom).symm
    _ = Spec.map (𝟙 C) ≫ Spec.map a :=
      congrArg (fun w : C ⟶ C => Spec.map w ≫ Spec.map a) e.inv_hom_id
    _ = (𝟙 (Spec C)) ≫ Spec.map a :=
      congrArg (fun w : Spec C ⟶ Spec C => w ≫ Spec.map a) (Spec.map_id C)
    _ = Spec.map a := Category.id_comp _

set_option backward.isDefEq.respectTransparency.types false in
theorem actual_native_affine_residue_stalk_triangle
    (R : CommRingCat.{u}) (p : PrimeSpectrum R) :
    Spec.map ((Spec R).residue p ≫ (Scheme.Spec.residueFieldIso R p).hom) ≫
      (Spec R).fromSpecStalk p =
      Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)) := by
  exact spec_residue_triangle_cancel ((Spec R).residue p)
    (Scheme.Spec.residueFieldIso R p)
    (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)) ((Spec R).fromSpecStalk p)
    (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (R := R) (x := p))

end
end BiranII.NativeAffineResidueStalkTriangle
