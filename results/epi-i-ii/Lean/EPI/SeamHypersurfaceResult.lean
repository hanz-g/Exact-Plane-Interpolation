import EPI.SeamHypersurfaceGlue

/-! The ideal sheaf of a homogeneous equation commutes with arbitrary base change. -/
namespace EPI.Incidence.Coble.Hypersurface
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
variable {i k : Fin (n+1)}
variable {d : ℕ} {F : MvPolynomial (Fin (n+1)) R}
def ideal (t : F.IsHomogeneous d) : (space R n).IdealSheafData := (existence t).exists.choose

theorem restrict (t : F.IsHomogeneous d) (i : Fin (n+1)) :
    (ideal t).comap (inclusion R i) = localIdeal F i :=
  (existence t).exists.choose_spec i

theorem unique (t : F.IsHomogeneous d) {I : (space R n).IdealSheafData}
    (h : ∀ i : Fin (n+1), I.comap (inclusion R i) = localIdeal F i) :
    I = ideal t := (existence t).unique h (restrict t)

theorem base_equation (σ : R →+* S) (F : MvPolynomial (Fin (n+1)) R) (i : Fin (n+1)) :
    MvPolynomial.map σ (equation F i) = equation (MvPolynomial.map σ F) i :=
  DFunLike.congr_fun (PlaneBase.commute σ i) F

theorem under_base (σ : R →+* S) (t : F.IsHomogeneous d) :
    (ideal t).comap (PlaneBase.project σ n) = ideal (t.map σ) := by
  apply unique
  intro i
  rw [← comap_comp,PlaneBase.chart,comap_comp,restrict,localIdeal,localIdeal,
    PlaneBase.affine,pull,base_equation]

end
end EPI.Incidence.Coble.Hypersurface
