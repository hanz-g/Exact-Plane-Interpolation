import EPIEllipticScalarScalarEquations
import EPIPaperIIntrinsicJetFlags

/-! Use precisely the affine transition on the crossing layer of Section 3 for the scalar projection in Section 5. -/
namespace EPI.Elliptic.Scalar
open Polynomial
set_option autoImplicit false
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} {s : PowerSeries K}
local notation "P₀" => PowerSeries K

open EPI.Incidence.Coble.TwoWeights
variable {u : ℕ → ℕ} {t c b : PowerSeries K}


def tuple (t c : P₀) (x : Coords K n) : Coords K n :=
  shift 1 c (powerScale t x)

theorem triangular (x : Coords K n) (c : P₀) (i : Fin (n+1)) :
    combination c x i.val = shift 1 (-c) x i := by
  unfold combination shift
  apply Finset.sum_congr rfl
  intro j _
  unfold entry
  rw [one_pow,one_mul]
  ring

theorem tuple_coeff (t c : P₀) (x : Coords K n) (i : Fin (n+1)) :
    (project t c x).coeff i.val = tuple t c x i := by
  have e := (combination_eq (-c) (powerScale t x) i.val).trans (triangular _ _ i)
  rwa [neg_neg] at e

theorem tuple_poly (t c : P₀) (x : Coords K n) :
    binary (tuple t c x) = project t c x := by
  have d : (project t c x).natDegree ≤ n := by rw [project,natDegree_taylor];exact degree_binary _
  rw [show tuple t c x = fun i => (project t c x).coeff i.val from
    funext fun i => (tuple_coeff t c x i).symm,recover d]

theorem tuple_injective (l : t ≠ 0) (c : P₀) :
    Function.Injective (tuple (n:=n) t c) := by
  intro x y e
  apply project_injective l c
  rw [← tuple_poly,← tuple_poly,e]

end
end EPI.Elliptic.Scalar
