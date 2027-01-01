import EPI.NormalPairing

/-! The mixed derivative on the affine chart is the restriction of the homogeneous polar to the subspace of vectors with zero first coordinate. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

open Module
variable {e : FieldOfDefinition →+* K} {d m n : ℕ} {a : Div}

variable {i : Fin 9} {j : Ten} {b : Branch} {Q U : H 2 K}

def up (K : Type*) [Field K] : (Fin 2 → K) →ₗ[K] (Fin 3 → K) where
  toFun u := ![0,u 0,u 1]
  map_add' u v := by funext i;fin_cases i <;> simp
  map_smul' c u := by funext i;fin_cases i <;> simp

theorem dehom_derivative (i : Fin 2) (F : H 3 K) :
    pderiv i (affine F) = affine (pderiv i.succ F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [affine]
  | add f g h k => rw [map_add,map_add,h,k,map_add,map_add]
  | mul_X f j h =>
    rw [map_mul,pderiv_mul,pderiv_mul,map_add,map_mul,map_mul,h]
    have t : pderiv i (affine (MvPolynomial.X j : H 3 K)) =
        affine (pderiv i.succ (MvPolynomial.X j)) := by
      rw [affine,aeval_X]
      fin_cases i <;> fin_cases j <;> simp [pderiv_X]
    rw [t]

theorem affine_direction (u : Fin 2 → K) (F : H 3 K) :
    direction u (affine F) = affine (direction (up K u) F) := by
  simp only [direction,map_sum,map_mul,dehom_derivative]
  simp [up,Fin.sum_univ_three,Fin.sum_univ_two,affine]

theorem affine_diff (P : K × K) (u : Fin 2 → K) (F : H 3 K) :
    Image.diff (markCoordinate P) (affine F) u = Image.diff (planePoint P) F (up K u) := by
  rw [← direction_at,← direction_at,affine_direction,affine_value]

theorem affine_polar (P : K × K) (u w : Fin 2 → K) (F : H 3 K) :
    polar (markCoordinate P) u w (affine F) = polar (planePoint P) (up K u) (up K w) F := by
  rw [polar,affine_direction,affine_diff,polar]

theorem radial_projection (P : K × K) (b : Fin 3 → K) :
    ∃ u, up K u = b - b 0 • planePoint P := by
  refine ⟨![b 1 - b 0 * P.1,b 2 - b 0 * P.2],?_⟩
  funext i
  fin_cases i <;> simp [up,planePoint]

end
end EPI.Incidence.Coble.Normal
