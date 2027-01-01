import EPI.SeamPlaneBasePolynomial

/-! Projective n-space in the chosen polynomial coordinates commutes with arbitrary ring base change. -/
namespace EPI.Incidence.Coble.PlaneBase
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.Copies (SpecOf)
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
variable {i k : Fin (n+1)}
variable (σ : R →+* S)
theorem via_chart {A B X Y Z T : Scheme.{u}}
    {a : A ⟶ B} {u : A ⟶ X} {v : B ⟶ Y} {g : X ⟶ Y}
    {k : X ⟶ T} {l : Y ⟶ Z} {s : T ⟶ Z}
    (h : IsPullback a u v g) (b : IsPullback a (u ≫ k) (v ≫ l) s) :
    IsPullback (pullback.snd g v) (pullback.fst g v ≫ k) (v ≫ l) s :=
  b.of_iso h.flip.isoPullback (.refl _) (.refl _) (.refl _)
    (by simp) (by simp) (by simp) (by simp)

set_option backward.isDefEq.respectTransparency false in
theorem projective_square (n : ℕ) :
    IsPullback (project σ n) (ground S n) (ground R n) (ofRing σ) := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (ProjCoordinates.cover R n) fun i => ?_
  exact via_chart (chart_square σ i) (local_square σ i)

theorem over_ring (n : ℕ) : project σ n ≫ ground R n = ground S n ≫ ofRing σ :=
  (projective_square σ n).w

end
end EPI.Incidence.Coble.PlaneBase
