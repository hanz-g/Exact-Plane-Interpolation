import EPI.CuspBinary

/-! A formula for the restriction of a plane jet to the two branches of the first node, valid for every plane degree and prescribed order. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

variable {p : K × K} {d m n : ℕ}

open EPI.Leading
variable {r : ℕ}

def reducedTerm (x : Point K) (d m : ℕ) (u : Fin 2 →₀ ℕ) (c : K) :=
  axis K ^ (u.degree-m) *
    (C c * U x ^ u 0 * Image.W x ^ u 1 * V x 0 ^ (d-u.degree))

def jetTrace (x : Point K) (d m : ℕ) (f : R K) :=
  ∑ u ∈ f.support, reducedTerm x d m u (f.coeff u)

theorem centered_zero (i : Fin 2) :
    originAt ((0,0) : K × K) i = MvPolynomial.X i.succ := by
  simp [originAt,show markCoordinate ((0,0) : K × K) i = 0 by fin_cases i <;> rfl]

theorem pull_centered (x : Point K) (u : Fin 2 →₀ ℕ) (l : m ≤ u.degree) (c : K) (d : ℕ) :
    pull x (centered (0,0) d u c) = axis K ^ m * reducedTerm x d m u c := by
  have e : pull x (C c) = C c := (pull x).commutes c
  simp only [centered,centered_zero,map_mul,map_pow,pull_X,e,reducedTerm,
    show (0:Fin 2).succ = (1:Fin 3) from rfl,show (1:Fin 2).succ = (2:Fin 3) from rfl]
  rw [pull_X,pull_X,factor_y,factor_z,← mul_assoc (axis K ^ m),← pow_add,Nat.add_sub_of_le l,degree_eq,pow_add,
    mul_pow,mul_pow,axis]
  ring

theorem trace_formula (h : F.IsHomogeneous d) (m' : affine F ∈ markedIdeal (0,0) ^ m)
    (x : Point K) : pull x F = axis K ^ m * jetTrace x d m (affine F) := by
  have t := centered_expand (0,0) h
  rw [unshift] at t
  conv_lhs => rw [t,map_sum]
  rw [jetTrace,mul_sum]
  apply sum_congr rfl
  intro u q
  exact pull_centered x u (minimum m' (by rwa [unshift])) _ _

theorem trace_at (x : Point K) (z : Fin 2 → K) (h : eval z (axis K) = 0)
    (b : f ∈ markedIdeal (0,0) ^ m) (d : ℕ) :
    eval z (jetTrace x d m f) = (eval z (V x 0))^(d-m) *
      eval ![eval z (U x),eval z (Image.W x)] (top m f) := by
  have l (u) (r : u ∈ f.support) : m ≤ u.degree := minimum b (by rwa [unshift])
  have q : (top m f).support ⊆ f.support := by
    intro i r
    by_contra t
    rw [mem_support_iff,top,coeff_homogeneousComponent,notMem_support_iff.mp t] at r
    simp at r
  rw [jetTrace,map_sum,Torsion.eval_larger _ q,mul_sum]
  apply sum_congr rfl
  intro i r
  rcases (l i r).eq_or_lt with w|w
  · simp [reducedTerm,top,coeff_homogeneousComponent,w]
    ring
  simp [reducedTerm,top,coeff_homogeneousComponent,ne_of_gt w,h,
    zero_pow (show i.degree-m ≠ 0 by omega)]

end
end EPI.Incidence.Coble.Cusp
