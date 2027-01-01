import EPIEllipticExtensionOneDimensional

/-! If the curve has only constant functions, the quotient automorphism is forced. No choice of scale is retained. -/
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


theorem one_iso (R S : ExtRow A B)
    (h : Module.finrank K (Cohomology (F.functor.obj A) 1) = 1)
    (b : Module.finrank K (Cohomology (unitLine X) 0) = 1)
    (r : boundary s R ≠ 0) (t : boundary s S ≠ 0)
    (m : Subsingleton (B ⟶ A)) :
    ∃! e : R.E ≅ S.E, ∃ a : B ≅ B, R.Oriented S a e := by
  obtain ⟨x,⟨_,a,⟨u,e,v,_⟩,_⟩,_⟩ := unique_scale s R S h r t m
  refine ⟨e,⟨a,v⟩,?_⟩
  rintro f ⟨a',w⟩
  have q : generator s ≠ 0 := by
    intro z
    exact t (by rw [boundary,z,map_zero])
  have j := (cohomologyBaseLinearEquivOfIso K s.symm 0).finrank_eq.trans b
  obtain ⟨y,hy⟩ := exists_smul_eq_of_finrank_eq_one j q (read s a'.hom)
  have l (g : R.E ≅ S.E) (i : B ≅ B) (d : R.Oriented S i g)
      (z : K) (c : read s i.hom = z • generator s) :
      z • boundary s S = boundary s R := by
    have H := scaled_class s S c
    rw [boundary_along] at H
    exact H.symm.trans (boundary_natural s R S g.hom i.hom d.1 d.2).symm
  have eq := smul_left_injective K t ((l f a' w y hy.symm).trans (l e a v x u).symm)
  have eq' : a'.hom = a.hom := (read_bijective s).1
      (hy.symm.trans ((congrArg (· • generator s) eq).trans u.symm))
  exact Iso.ext (map_unique R S m (w.1.trans v.1.symm)
    (w.2.trans ((congrArg (R.p ≫ ·) eq').trans v.2.symm)))

end
end EPI.ExtRow
