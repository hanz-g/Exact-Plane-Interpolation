import EPI.SeamProjCoordinates

/-! Dehomogenization recovers every normalized coordinate, and the ratios generate the full degree-zero localization. -/
namespace EPI.Incidence.Coble.ProjCoordinates
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
variable {i k : Fin (n+1)}
variable (R : Type u) [CommRing R] (i : Fin (n+1))
theorem onto : Function.Surjective (normalized R i) := by
  have h := adjoin_range_awayXRatio (R:=R) i
  rw [Algebra.adjoin_range_eq_range_aeval,← composite,AlgHom.range_eq_top] at h
  intro t
  obtain ⟨z,rfl⟩ := h t
  exact ⟨dehom R i z,rfl⟩

theorem dehom_unit : IsUnit ((dehom R i).toRingHom (X i)) := by
  change IsUnit (dehom R i (X i))
  rw [dehom_pivot]
  exact isUnit_one

def affineRead : LocalizationAt R i →+* MvPolynomial (Fin n) R :=
  Away.lift (graded R n) (dehom R i).toRingHom (dehom_unit R i)

theorem read_comp : (affineRead R i).comp (aeval (awayXRatio (R:=R) i)).toRingHom =
    (dehom R i).toRingHom :=
  (dehom R i).toRingHom.lift_comp_aeval_awayXRatio i (dehom_pivot R i)

theorem read_ratio (j : Fin (n+1)) :
    affineRead R i (awayXRatio i j) = coords R i j := by
  have h := DFunLike.congr_fun (read_comp R i) (X j)
  change affineRead R i (aeval (awayXRatio (R:=R) i) (X j)) = dehom R i (X j) at h
  rw [aeval_X,dehom_X] at h
  exact h

theorem read_scalar (a : R) :
    affineRead R i (algebraMap R (LocalizationAt R i) a) = C a := by
  have h := DFunLike.congr_fun (read_comp R i) (C a)
  change affineRead R i (aeval (awayXRatio (R:=R) i) (C a)) = dehom R i (C a) at h
  rw [aeval_C,dehom,aeval_C] at h
  exact h

end
end EPI.Incidence.Coble.ProjCoordinates
