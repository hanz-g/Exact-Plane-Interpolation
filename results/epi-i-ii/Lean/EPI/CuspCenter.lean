import EPI.CuspQuotient

/-! Centered homogeneous expansions at a marked point. The bound is the original plane degree and the lower support bound is the prescribed vanishing order. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

variable {p : K × K} {d m n : ℕ}

def originAt (p : K × K) (i : Fin 2) : H 3 K :=
  MvPolynomial.X i.succ - C (markCoordinate p i)*MvPolynomial.X 0

theorem origin_hom (p : K × K) (i : Fin 2) : (originAt p i).IsHomogeneous 1 := by
  exact (isHomogeneous_X _ _).sub ((isHomogeneous_C (Fin 3) _).mul (isHomogeneous_X _ _))

theorem origin_affine (p : K × K) (i : Fin 2) :
    shift p (affine (originAt p i)) = MvPolynomial.X i := by
  fin_cases i <;> simp [originAt,affine,MvPolynomial.algebraMap_eq,shift_X,shift_C]

theorem shift_degree (p : K × K) (f : R K) : (shift p f).totalDegree ≤ f.totalDegree := by
  have l (i : Fin 2) : (shift p (MvPolynomial.X i)).totalDegree ≤ 1 := by
    rw [shift_X]
    exact (totalDegree_add _ _).trans (by simp [totalDegree_X])
  conv_lhs => rw [f.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro i w
  conv_lhs => rw [← index_eta i,index_monomial,map_mul,map_mul,shift_C,map_pow,map_pow]
  have a := (totalDegree_pow (shift p (MvPolynomial.X 0)) (i 0)).trans
    ((Nat.mul_le_mul_left _ (l 0)).trans_eq (mul_one _))
  have b := (totalDegree_pow (shift p (MvPolynomial.X 1)) (i 1)).trans
    ((Nat.mul_le_mul_left _ (l 1)).trans_eq (mul_one _))
  have c : i.degree ≤ f.totalDegree := le_totalDegree w
  rw [degree_eq] at c
  refine (totalDegree_mul _ _).trans (le_trans
    (Nat.add_le_add ((totalDegree_mul _ _).trans (Nat.add_le_add le_rfl a)) b) ?_)
  rwa [totalDegree_C,zero_add]

def centered (p : K × K) (d : ℕ) (u : Fin 2 →₀ ℕ) (c : K) : H 3 K :=
  C c * originAt p 0 ^ u 0 * originAt p 1 ^ u 1 * MvPolynomial.X 0 ^ (d-u.degree)

theorem centered_hom (p : K × K) (u : Fin 2 →₀ ℕ) (c : K) (h : u.degree ≤ d) :
    (centered p d u c).IsHomogeneous d := by
  have t := (((isHomogeneous_C (Fin 3) c).mul ((origin_hom p 0).pow (u 0))).mul
    ((origin_hom p 1).pow (u 1))).mul (isHomogeneous_X_pow 0 (d-u.degree))
  simpa only [centered,mul_one,one_mul,zero_add,← degree_eq,Nat.add_sub_of_le h] using t

theorem centered_affine (p : K × K) (d : ℕ) (u : Fin 2 →₀ ℕ) (c : K) :
    shift p (affine (centered p d u c)) = monomial u c := by
  simp only [centered,map_mul,map_pow,origin_affine]
  have e : affine (MvPolynomial.X 0 : H 3 K) = 1 := aeval_X _ _
  rw [e,map_one (shift p),one_pow,mul_one,show affine (C c) = C c from affine.commutes c,shift_C,
    ← index_monomial,index_eta]

end
end EPI.Incidence.Coble.Cusp
