import EPI.SeamGlobalBridgeResult
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality

/-! Universal affine coordinates on a polynomial Proj, valid over any commutative ring. -/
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
abbrev graded (R : Type u) [CommRing R] (n : ℕ) :=
  homogeneousSubmodule (Fin (n+1)) R

abbrev LocalizationAt (R : Type u) [CommRing R] (i : Fin (n+1)) := Away (graded R n) (X i)

def coords (R : Type u) [CommRing R] (i : Fin (n+1)) : Fin (n+1) → MvPolynomial (Fin n) R :=
  Fin.insertNth (α:=fun _ => MvPolynomial (Fin n) R) i 1 X

theorem pivot (R : Type u) [CommRing R] (i : Fin (n+1)) : coords R i i = 1 :=
  Fin.insertNth_apply_same ..

theorem free (R : Type u) [CommRing R] (i : Fin (n+1)) (j : Fin n) :
    coords R i (i.succAbove j) = X j :=
  Fin.insertNth_apply_succAbove ..

def dehom (R : Type u) [CommRing R] (i : Fin (n+1)) :
    MvPolynomial (Fin (n+1)) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (coords R i)

theorem dehom_X (R : Type u) [CommRing R] (i k : Fin (n+1)) :
    dehom R i (X k) = coords R i k := aeval_X _ _

theorem dehom_pivot (R : Type u) [CommRing R] (i : Fin (n+1)) :
    dehom R i (X i) = 1 := (dehom_X ..).trans (pivot ..)

def normalized (R : Type u) [CommRing R] (i : Fin (n+1)) :
    MvPolynomial (Fin n) R →ₐ[R] LocalizationAt R i :=
  MvPolynomial.aeval (fun j => awayXRatio i (i.succAbove j))

theorem composite (R : Type u) [CommRing R] (i : Fin (n+1)) :
    (normalized R i).comp (dehom R i) =
      MvPolynomial.aeval (awayXRatio (R:=R) i) := by
  apply MvPolynomial.algHom_ext
  intro j
  rw [AlgHom.comp_apply,dehom_X,aeval_X]
  induction j using Fin.succAboveCases i with
  | x => rw [pivot,map_one,awayXRatio_self]
  | p j => rw [free,normalized,aeval_X]

end
end EPI.Incidence.Coble.ProjCoordinates
