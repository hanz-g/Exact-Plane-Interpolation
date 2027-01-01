import EPIEllipticExtensionQuotient

/-! Prescribed rescaling of the extension class by pullback along the quotient automorphism. -/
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


theorem scaled_class (D : ExtRow A B) {a : B ⟶ B} {x : K}
    (h : read s a = x • generator s) :
    boundary s (D.along a) = x • boundary s D := by
  rw [boundary_along,evaluate,h]
  exact _root_.map_smul (cohomologyδBaseLinear K X (D.short.map_of_exact F.functor) 0 1 rfl)
    x (generator s)

theorem rescale (R S : ExtRow A B) {x : K} (u : x ≠ 0)
    (v : boundary s R = x • boundary s S) :
    ∃ (a : B ≅ B) (e : R.E ≅ S.E), read s a.hom = x • generator s ∧
      R.i ≫ e.hom = S.i ∧ e.hom ≫ S.p = R.p ≫ a.hom := by
  obtain ⟨a,h⟩ := quotient_scale s u
  obtain ⟨k,i,p⟩ := (same_iff s R (S.along a.hom)).mpr
    (v.trans (scaled_class s S h).symm)
  let m : (S.along a.hom).E ⟶ S.E := Limits.pullback.fst S.p a.hom
  have l : (S.along a.hom).i ≫ m = S.i := S.into_fst a.hom
  have r : m ≫ S.p = (S.along a.hom).p ≫ a.hom := Limits.pullback.condition
  let φ : (S.along a.hom).sc ⟶ S.sc := ShortComplex.homMk (𝟙 A) m a.hom
    ((Category.id_comp _).trans l.symm) r
  have : IsIso φ.τ₁ := inferInstanceAs (IsIso (𝟙 A))
  have : IsIso φ.τ₃ := inferInstanceAs (IsIso a.hom)
  have : IsIso m := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ
    (S.along a.hom).short S.short
  refine ⟨a,k.trans (asIso m),h,?_,?_⟩
  · rw [Iso.trans_hom,asIso_hom,← Category.assoc,i,l]
  rw [Iso.trans_hom,asIso_hom,Category.assoc,r,← Category.assoc,p]

end
end EPI.ExtRow
