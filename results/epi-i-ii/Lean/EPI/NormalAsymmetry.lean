import EPI.NormalSimple
import EPI.NormalExcess

/-! A sextic vanishing doubly on one selected branch and simply on its partner. The product is obtained from a quartic lift of the conductor, without an additional determinant calculation. -/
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

theorem member_site (h : F.IsHomogeneous d) (e : FieldOfDefinition →+* K)
    (z : eval (mark (point e) (ordered j)) F = 0) :
    affine F ∈ markedIdeal (site (point e) j) ^ 1 := by
  rw [mem_one,affine_value]
  rw [homogeneous,h.eval_smul] at z
  exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ (chart e j))

theorem asymmetry [CharZero K] (e : FieldOfDefinition →+* K) (l : ordered j = some i) :
    ∃ G : H 3 K, G.IsHomogeneous 6 ∧
      affine G ∈ markedIdeal (site (point e) j) ^ 1 ∧
      ell (point e) (some i,false)^2 ∣ pull (point e) G ∧
      SimpleAt (point e) (some i,true) (pull (point e) G) := by
  let x := point e
  let u := ell x (some i,false) * MvPolynomial.X 1 ^ 3
  have h : u.IsHomogeneous 4 :=
    (linear_vanish _).mul (isHomogeneous_X_pow 1 3)
  obtain ⟨A,r,w,y,_⟩ := lift_branch (opens e) (point_solves e) (some i) h
  let X := (MvPolynomial.X (0 : Fin 3) : H 3 K)
  have a : (A * X^2).IsHomogeneous 6 := r.mul (isHomogeneous_X_pow _ _)
  refine ⟨A*X^2,a,member_site a e ?_,?_,?_⟩
  · rw [l,map_mul,y,zero_mul]
  · obtain ⟨s,z,_⟩ := conductor_simple_at (opens e) (some i,false)
    rw [map_mul,w,z]
    apply dvd_mul_of_dvd_left
    rw [pow_two]
    exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)
  · have b : eval (branch x (some i,true)) u ≠ 0 := by
      rw [show u = ell x (some i,false) * MvPolynomial.X 1 ^ 3 from rfl,map_mul,
        map_pow,eval_X]
      exact mul_ne_zero (other_ne (opens e) (by simp)) (pow_ne_zero _ one_ne_zero)
    rw [map_mul,w,map_pow,show pull (point e) X = V (point e) 0 from pull_X _ _]
    exact ((conductor_simple_at (opens e) _).mul b).mul
      (by rw [map_pow];exact pow_ne_zero _ (chart_right e l))

theorem quartic_simple (e : FieldOfDefinition →+* K)
    (h : pull (point e) F = axis K ^ 2 * finite (point e) ^ 1 * Q)
    (l : eval (branch (point e) (some i,true)) Q ≠ 0) :
    SimpleAt (point e) (some i,true) (pull (point e) F) := by
  rw [h,pow_one,mul_comm (axis K ^ 2)]
  refine ((finite_simple (opens e) i true).mul ?_).mul l
  simp [axis,branch,(opens e).nonzero]

end
end EPI.Incidence.Coble.Normal
