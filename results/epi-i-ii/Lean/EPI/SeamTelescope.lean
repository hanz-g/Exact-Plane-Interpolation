import EPI.SeamTranslate

/-! The auxiliary columns form an identity after summation with the weights j^(m-i) h^i. No division by h is used. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

variable {T : Type*} [CommRing T] {u w : Fin (m+1) → A} {c : A}

variable {W R' : Fin (m+1) → R K}

variable {w r g₀ g₁ : Levels → R K}

variable {G : Fin (m+1) → R K} {g' : Fin (m+1) → A}

def following (G : Fin (m+1) → A) (i : Fin (m+1)) : A :=
  if h : i.val < m then G ⟨i.val+1,by omega⟩ else 0

theorem following_last (G : Fin (m+1) → A) : following G (Fin.last m) = 0 := by
  simp [following]

theorem following_cast (G : Fin (m+1) → A) (i : Fin m) : following G i.castSucc = G i.succ := by
  rw [following,dite_eq_left (show i.castSucc.val < m from i.isLt)]
  rfl

theorem telescopes (j h : A) (k : g' 0 = 0) :
    (∑ i, h * following g' i * j ^ i.rev.val * h ^ i.val) =
      ∑ i, j * g' i * j ^ i.rev.val * h ^ i.val := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ (f:=fun i => j * g' i * j ^ i.rev.val * h ^ i.val),
    following_last,k]
  simp only [mul_zero,zero_mul,add_zero,zero_add]
  apply sum_congr rfl
  intro i _
  have y : i.castSucc.rev.val = i.succ.rev.val + 1 := by
    have := rev_total i.castSucc
    have := rev_total i.succ
    simp only [Fin.val_castSucc,Fin.val_succ] at *
    omega
  rw [following_cast,y,Fin.val_succ,Fin.val_castSucc,pow_succ,pow_succ h]
  ring

def adjustment (j h : A) (G : Fin (m+1) → A) (i : Fin (m+1)) : A :=
  h * following G i - j * G i

theorem adjustment_zero (j h : A) (k : g' 0 = 0) :
    Bridge.atPair j h (polynomial (adjustment j h g')) = 0 := by
  simp only [eval_poly,adjustment,sub_mul,sum_sub_distrib,telescopes j h k,sub_self]

theorem combine (j h : A) (k : g' 0 = 0) (u : Fin (m+1) → A) :
    Bridge.atPair j h (polynomial (fun i => u i + adjustment j h g' i)) =
      Bridge.atPair j h (polynomial u) := by
  have l := adjustment_zero j h k
  rw [eval_poly] at l
  simp only [eval_poly,add_mul,sum_add_distrib,l,add_zero]

end
end EPI.Incidence.Coble.Seam
