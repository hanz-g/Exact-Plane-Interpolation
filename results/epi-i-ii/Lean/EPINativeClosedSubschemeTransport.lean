import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! Shared lemmas for the two interpolation papers. -/
noncomputable section
namespace EPI.NativeClosedSubschemeTransport
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem sameIdeal_subschemeι {B : Scheme.{u}} {K K' : B.IdealSheafData} (h : K = K') :
    (eqToIso (congrArg (fun J : B.IdealSheafData => J.subscheme) h)).hom ≫ K'.subschemeι =
      K.subschemeι := by
  subst K'
  exact Category.id_comp _

theorem spec_top_kernel_comap {C D : CommRingCat.{u}} (f : C ⟶ D) :
    RingHom.ker (Spec.map f).appTop.hom =
      (RingHom.ker f.hom).comap (Scheme.ΓSpecIso C).hom.hom := by
  let e := (Scheme.ΓSpecIso D).hom
  have he : Function.Injective e.hom := (ConcreteCategory.bijective_of_isIso e).1
  have hcomp : e.hom.comp (Spec.map f).appTop.hom = f.hom.comp (Scheme.ΓSpecIso C).hom.hom :=
    congrArg (fun l : Γ(Spec C, ⊤) ⟶ D => l.hom) (Scheme.ΓSpecIso_naturality f)
  exact (RingHom.ker_comp_of_injective (Spec.map f).appTop.hom he).symm.trans
    ((congrArg (fun l => RingHom.ker l) hcomp).trans
      (RingHom.comap_ker f.hom (Scheme.ΓSpecIso C).hom.hom).symm)

end EPI.NativeClosedSubschemeTransport
