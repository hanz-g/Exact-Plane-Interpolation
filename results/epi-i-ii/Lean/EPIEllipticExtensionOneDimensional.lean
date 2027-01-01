import EPIEllipticExtensionTwist
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! In dimension one any two nonsplit extensions admit a unique comparison fixing the subline and scaling the quotient. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
variable {A B M N : X.Modules} {F : X.Modules ≌ X.Modules}
    (s : unitLine X ≅ F.functor.obj B)


def Oriented (R S : ExtRow A B) (a : B ≅ B) (e : R.E ≅ S.E) : Prop :=
  R.i ≫ e.hom = S.i ∧ e.hom ≫ S.p = R.p ≫ a.hom

theorem unique_scale (R S : ExtRow A B)
    (h : Module.finrank K (Cohomology (F.functor.obj A) 1) = 1)
    (r : boundary s R ≠ 0) (t : boundary s S ≠ 0)
    (m : Subsingleton (B ⟶ A)) :
    ∃! x : K, x ≠ 0 ∧ ∃! a : B ≅ B, read s a.hom = x • generator s ∧
      ∃! e : R.E ≅ S.E, R.Oriented S a e := by
  obtain ⟨x,hx⟩ := exists_smul_eq_of_finrank_eq_one h t (boundary s R)
  have u : x ≠ 0 := fun e => r (by rw [← hx,e,zero_smul])
  obtain ⟨a,e,j,i,p⟩ := rescale s R S u hx.symm
  refine ⟨x,⟨u,⟨a,⟨j,⟨e,⟨i,p⟩,fun f b =>
    Iso.ext (map_unique R S m (b.1.trans i.symm) (b.2.trans p.symm))⟩⟩,?_⟩⟩,?_⟩
  · exact fun b q => Iso.ext ((read_bijective s).1 (q.1.trans j.symm))
  rintro y ⟨_,b,⟨l,f,⟨v,w⟩,_⟩,_⟩
  have k := boundary_natural s R S f.hom b.hom v w
  have z := scaled_class s S l
  rw [boundary_along] at z
  exact (smul_left_injective K t) (z.symm.trans (k.symm.trans hx.symm))

end
end EPI.ExtRow
