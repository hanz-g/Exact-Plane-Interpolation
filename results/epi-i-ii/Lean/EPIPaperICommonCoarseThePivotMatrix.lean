import EPIPaperICommonCoarseRankTwoAtTheArc
import EPIPaperICommonCoarsePivotEvaluation

/-! I, §7.5. A determinant-one matrix, its explicit adjugate, shear and normalized entries. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
universe u
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
variable {R S V W : Type u} [CommRing R] [CommRing S] {d : ℕ}

section
/-! I, §7.5. An explicit pair map and its base changes. -/
variable (a b c e : R)

/-- The entries are listed row by row. -/
def twoByTwo : Two R where
  toFun x j := if j then c*x false + e*x true else a*x false + b*x true
  map_add' x y := by
    funext j
    cases j <;> simp [mul_add] <;> ring
  map_smul' t x := by
    funext j
    cases j <;> simp [mul_add] <;> ring

theorem row_zero (x : Bool → R) :
    twoByTwo a b c e x false = a*x false + b*x true := rfl

theorem row_one (x : Bool → R) :
    twoByTwo a b c e x true = c*x false + e*x true := rfl

theorem row_entries : twoByTwo a b c e (std R false) false = a ∧
    twoByTwo a b c e (std R true) false = b ∧
    twoByTwo a b c e (std R false) true = c ∧
    twoByTwo a b c e (std R true) true = e := by
  simp [row_zero,row_one,std]

theorem extend_matrix (g : R →+* S) :
    extendPair g (twoByTwo a b c e) = twoByTwo (g a) (g b) (g c) (g e) := by
  apply (std S).ext
  intro i
  rw [extendPair_std]
  funext j
  cases i <;> cases j <;> simp [row_zero,row_one,std]
end

section
/-! I, §7.5. The pivot matrix has determinant one and its inverse is the adjugate over any ring. -/
variable (a : Rˣ) (b c : R)

theorem adjugate_left (x y z t : R) (h : x*t - y*z = 1) :
    Function.LeftInverse (twoByTwo t (-y) (-z) x) (twoByTwo x y z t) := by
  intro q
  funext i
  cases i
  · simp only [row_zero,row_one]
    linear_combination q false * h
  simp only [row_one,row_zero]
  linear_combination q true * h

def pivot := twoByTwo (a:R) b c ((↑a⁻¹:R)*(1+c*b))

def unpivot := twoByTwo ((↑a⁻¹:R)*(1+c*b)) (-b) (-c) (a:R)

theorem pivot_det : (a:R)*((↑a⁻¹:R)*(1+c*b)) - b*c = 1 := by
  rw [← mul_assoc,Units.mul_inv,one_mul,mul_comm c,add_sub_cancel_right]

theorem pivot_left : Function.LeftInverse (unpivot a b c) (pivot a b c) :=
  adjugate_left _ _ _ _ (pivot_det a b c)

theorem pivot_right : Function.LeftInverse (pivot a b c) (unpivot a b c) := by
  have h : (↑a⁻¹:R)*(1+c*b)*a - (-b)*(-c) = 1 := by
    rw [mul_comm _ (a:R),neg_mul_neg]
    exact pivot_det a b c
  simpa only [pivot,unpivot,neg_neg] using adjugate_left _ _ _ _ h

def pivotEquiv : (Bool → R) ≃ₗ[R] (Bool → R) where
  toLinearMap := pivot a b c
  invFun := unpivot a b c
  left_inv := pivot_left a b c
  right_inv := pivot_right a b c
end

section
/-! I, §7.5. The actual matrix on the punctured line differs from the marked one by a single shear. -/
open Polynomial
variable {K : Type u} [Field K] {z : Fin 3 → K} {u v : Fin 3 → ℤ} {N l : ℕ}
variable (c : Away z R) (h : IsUnit (c.φ X))
variable (p : PivotPolys z u v N l)

def slide (t : R) := twoByTwo 1 t 0 1

theorem pivot_slide (a : Rˣ) (b c : R) :
    pivot a b c = (pivot a 0 c).comp (slide ((↑a⁻¹:R)*b)) := by
  apply LinearMap.ext
  intro x
  funext i
  cases i
  · simp only [LinearMap.comp_apply,slide,pivot,row_zero,row_one]
    linear_combination -(b * x true) * a.mul_inv
  simp only [LinearMap.comp_apply,slide,pivot,row_zero,row_one]
  ring

namespace PivotPolys

def matrix := pivot (c.prod u) (p.upper c h) (p.lower c)

def offDiagonal := (↑(c.prod u)⁻¹:R) * p.upper c h

theorem factor :
    p.matrix c h = (pivot (c.prod u) 0 (p.lower c)).comp (slide (p.offDiagonal c h)) :=
  pivot_slide _ _ _

theorem map_matrix (g : R →+* S) :
    extendPair g (p.matrix c h) = p.matrix (c.map g) (h.map g) := by
  simp only [matrix,pivot,extend_matrix,map_mul,map_add,map_one,c.eval_prod,c.inv_prod,
    p.map_lower,p.map_upper]
end PivotPolys
end

section
/-! I, §7.5. Normalization subtracts the order of the source column from the target row. -/
open Pole
variable {K : Type u} [Field K]

theorem diagonal_row (a b : R) (x : Bool → R) (i : Bool) :
    diagonal a b x i = (if i then b else a) * x i := by
  have e : diagonal a b = twoByTwo a 0 0 b := by
    apply (std R).ext
    intro j
    rw [diagonal,ofColumns_std]
    funext k
    cases k <;> cases j <;> simp [row_zero,row_one,std]
  rw [e]
  cases i <;> simp [row_zero,row_one]

theorem normalized_entry (p : Two (LaurentSeries K)) (a b x y : ℤ) (i j : Bool) :
    normalized p a b x y (std _ i) j =
      param K ^ ((if j then b else a) - (if i then y else x)) * p (std _ i) j := by
  rw [normalized,LinearMap.comp_apply,LinearMap.comp_apply,diagonal_row]
  rw [diagonal,ofColumns_std,map_smul,Pi.smul_apply,smul_eq_mul]
  cases i <;> cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true,sub_eq_add_neg,
    zpow_add₀ (show param K ≠ 0 from variable_ne_zero),mul_assoc]
end

end
end EPI.FastChain.Coarse
