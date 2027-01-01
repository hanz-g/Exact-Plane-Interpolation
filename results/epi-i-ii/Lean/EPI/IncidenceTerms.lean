import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! An exact secant factorization for a square system of polynomial equations. It simultaneously controls uniqueness and every digit of a lift. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix
variable {ι R S : Type*} [CommRing R] [CommRing S]

/-- Arithmetic expressions for the incidence equations, with no singular
operations on an affine coordinate chart. -/
inductive Term (ι : Type*) where
  | num (n : ℕ)
  | var (i : ι)
  | plus (x y : Term ι)
  | minus (x y : Term ι)
  | times (x y : Term ι)

namespace Term

instance : Add (Term ι) := ⟨plus⟩
instance : Sub (Term ι) := ⟨minus⟩
instance : Mul (Term ι) := ⟨times⟩
instance (n : ℕ) : OfNat (Term ι) n := ⟨num n⟩

def atPoint (x : ι → R) : Term ι → R
  | num n => n
  | var i => x i
  | plus u v => atPoint x u + atPoint x v
  | minus u v => atPoint x u - atPoint x v
  | times u v => atPoint x u * atPoint x v

variable [DecidableEq ι]

/-- On the diagonal these are formal partial derivatives. Off the
diagonal they give the exact difference with no remainder term. -/
def delta (x y : ι → R) (j : ι) : Term ι → R
  | num _ => 0
  | var i => if j=i then 1 else 0
  | plus u v => delta x y j u + delta x y j v
  | minus u v => delta x y j u - delta x y j v
  | times u v => atPoint x u * delta x y j v + atPoint y v * delta x y j u

omit [DecidableEq ι] in
theorem map (f : R →+* S) (x : ι → R) (t : Term ι) :
    f (atPoint x t) = atPoint (f ∘ x) t := by
  induction t <;> simp [atPoint, *]

theorem delta_map (f : R →+* S) (x y : ι → R) (j : ι) (t : Term ι) :
    f (delta x y j t) = delta (f ∘ x) (f ∘ y) j t := by
  induction t <;> simp [delta,map,apply_ite f, *]

theorem diff [Fintype ι] (x y : ι → R) (t : Term ι) :
    ∑ j, delta x y j t*(x j-y j) = atPoint x t-atPoint y t := by
  induction t with
  | num n => simp [delta,atPoint]
  | var i => simp [delta,atPoint,ite_mul]
  | plus u v a b =>
    simp only [delta,atPoint,add_mul,sum_add_distrib,a,b]
    ring
  | minus u v a b =>
    simp only [delta,atPoint,sub_mul,sum_sub_distrib,a,b]
    ring
  | times u v a b =>
    simp only [delta,atPoint,add_mul,mul_assoc,sum_add_distrib,← mul_sum,a,b]
    ring

end Term

abbrev Equations (ι : Type*) := ι → Term ι

def value (F : Equations ι) (x : ι → R) (i : ι) := Term.atPoint x (F i)

def slope [DecidableEq ι] (F : Equations ι) (x y : ι → R) : Matrix ι ι R :=
  Matrix.of fun i j => Term.delta x y j (F i)

theorem value_map (f : R →+* S) (F : Equations ι) (x : ι → R) :
    f ∘ value F x = value F (f ∘ x) := funext fun i => Term.map f x (F i)

theorem slope_map [DecidableEq ι] (f : R →+* S) (F : Equations ι) (x y : ι → R) :
    (slope F x y).map f = slope F (f ∘ x) (f ∘ y) := by
  ext i j
  exact Term.delta_map f x y j (F i)

theorem slope_mul [DecidableEq ι] [Fintype ι] (F : Equations ι) (x y : ι → R) :
    (slope F x y) *ᵥ (x-y) = value F x - value F y := by
  funext i
  exact Term.diff x y (F i)

end
end EPI.Incidence
