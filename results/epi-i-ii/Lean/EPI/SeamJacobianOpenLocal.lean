import EPI.SeamJacobianOpenPoint

/-! Transfer a smooth neighbourhood between the global closed subscheme and a local presentation with the same kernel. -/
namespace EPI.Incidence.Coble.JacobianOpen
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.RelativeCurve
variable {K : Type u} [Field K] {R : Type u} [CommRing R]
variable {X Y Z B : Scheme.{u}}
def At (I : X.IdealSheafData) (f : X ⟶ B) (x : X) :=
  ∀ y, I.subschemeι y = x → Good (I.subschemeι ≫ f) y

theorem global {I : X.IdealSheafData} {f : X ⟶ B} (h : ∀ x, At I f x) :
    SmoothOfRelativeDimension 1 (I.subschemeι ≫ f) :=
  smooth (fun y => h _ y rfl)

theorem compare (I : X.IdealSheafData) (f : X ⟶ B) (j : Y ⟶ X) [IsOpenImmersion j]
    (m : Z ⟶ Y) [IsClosedImmersion m] (t : I.comap j = m.ker) (y : Y) :
    At I f (j y) ↔ ∀ z, m z = y → Good (m ≫ j ≫ f) z := by
  have e : I.subschemeι.ker.comap j = m.ker := by rw [ker_subschemeι,t]
  let k := overlay m j I.subschemeι e
  have a : k ≫ I.subschemeι = m ≫ j := overlay_fac m j I.subschemeι e
  constructor
  · rintro h z rfl
    have b := pull k z (h (k z) (congrArg (fun φ : Z ⟶ X => φ z) a))
    rwa [← Category.assoc,a,Category.assoc] at b
  intro h x b
  have l : x ∈ Set.range k := by
    rw [show Set.range k = _ from overlay_range m j I.subschemeι e]
    exact ⟨y,b.symm⟩
  obtain ⟨z,rfl⟩ := l
  have q := h z (j.isOpenEmbedding.injective ((congrArg (fun φ : Z ⟶ X => φ z) a).symm.trans b))
  rw [← Category.assoc,← a,Category.assoc] at q
  exact push k z q

theorem restrict (I : X.IdealSheafData) (f : X ⟶ B) (j : Y ⟶ X) [IsOpenImmersion j] (y : Y) :
    At I f (j y) ↔ At (I.comap j) (j ≫ f) y :=
  compare I f j (I.comap j).subschemeι (ker_subschemeι _).symm y

end
end EPI.Incidence.Coble.JacobianOpen
