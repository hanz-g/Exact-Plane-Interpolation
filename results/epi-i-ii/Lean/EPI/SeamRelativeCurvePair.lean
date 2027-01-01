import EPI.SeamRelativeCurveDisc

/-! Check both equations on the same cover, with arbitrary changes of the base. -/
namespace EPI.Incidence.Coble.RelativeCurve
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
variable {X Y Z S : Scheme.{u}}
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.LocalDisk
variable {K : Type u} [Field K] {m : ℕ}
def Both {X S : Scheme.{u}} (I J : X.IdealSheafData) (f : X ⟶ S) :=
  I.IsRelativeEffectiveCartier f ∧ J.IsRelativeEffectiveCartier f

theorem local_pair (I J : X.IdealSheafData) (f : X ⟶ S)
    (h : ∀ x : X, ∃ (W : Scheme.{u}) (g : W ⟶ X) (_ : IsOpenImmersion g),
      x ∈ Set.range g ∧ Both (I.comap g) (J.comap g) (g ≫ f)) : Both I J f := by
  constructor
  · apply by_charts
    intro x
    obtain ⟨W,g,t,v,a,b⟩ := h x
    exact ⟨W,g,t,v,a⟩
  apply by_charts
  intro x
  obtain ⟨W,g,t,v,a,b⟩ := h x
  exact ⟨W,g,t,v,b⟩

theorem Both.pull {I J : X.IdealSheafData} {f : X ⟶ S} (p : Both I J f)
    (g : Y ⟶ X) [Flat g] : Both (I.comap g) (J.comap g) (g ≫ f) :=
  ⟨p.1.comap_of_flat _,p.2.comap_of_flat _⟩

theorem Both.change {I J : X.IdealSheafData} {f : X ⟶ S} (p : Both I J f)
    {g : Y ⟶ X} {l : Y ⟶ Z} {k : Z ⟶ S} (q : IsPullback g l f k) :
    Both (I.comap g) (J.comap g) l :=
  ⟨p.1.comap_of_isPullback q,p.2.comap_of_isPullback q⟩

theorem two {D : NodeLocal.Expansion K 11} {E : NodeLocal.Expansion K 1} (t : SeamAffine.Two D E) :
    Both (principal (whole D)) (principal (whole E))
      (Copies.projection (PowerSeries K) (Bin (PowerSeries K))) :=
  ⟨whole_relative t.fast,whole_relative t.slow⟩

end
end EPI.Incidence.Coble.RelativeCurve
