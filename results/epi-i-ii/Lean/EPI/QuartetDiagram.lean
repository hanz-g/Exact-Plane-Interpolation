import EPI.QuartetBound

/-! Four possible residual systems and the three chosen heavier pairs of §7. An odd triangle is indexed by the order at its outside vertex. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false

inductive Core
  | evenStar (b : ℕ)
  | evenTriangle (b : ℕ)
  | oddStar (b : ℕ)
  | oddTriangle (outside : ℕ)
  deriving DecidableEq

namespace Core

def star : Core → Bool
  | evenStar _ | oddStar _ => true
  | _ => false

def even : Core → Bool
  | evenStar _ | evenTriangle _ => true
  | _ => false

def b : Core → ℕ
  | evenStar m | evenTriangle m | oddStar m => m
  | oddTriangle m => m+1

def first : Core → ℕ
  | oddStar m => m+1
  | u => u.b

def last : Core → ℕ
  | oddTriangle m => m
  | u => u.b

def h : Core → ℕ
  | oddStar m => 2*m+1
  | u => 2*u.b

def defect (u : Core) := if u.even then u.b else 0

theorem half (u : Core) : u.h / 2 = u.b := by
  cases u <;> simp only [h,b] <;> omega

end Core

structure Diagram where
  core : Core
  p : ℕ
  q : ℕ
  r : ℕ

namespace Diagram
variable (v : Diagram)

def x := v.core.first + v.p + v.q + if v.core.star then v.r else 0
def y := v.core.b + v.p + if v.core.star then 0 else v.r
def z := v.core.b + v.q + if v.core.star then 0 else v.r
def t := v.core.last + if v.core.star then v.r else 0
def l := v.core.h + v.p + v.q + v.r
def w := weights v.x v.y v.z v.t

theorem ab : v.x + v.y = v.l + v.p := by
  rcases v with ⟨u,_,_,_⟩
  cases u <;> simp [x,y,l,Core.first,Core.b,Core.star,Core.h] <;> omega

theorem ac : v.x + v.z = v.l + v.q := by
  rcases v with ⟨u,_,_,_⟩
  cases u <;> simp [x,z,l,Core.first,Core.b,Core.star,Core.h] <;> omega

theorem third : (if v.core.star then v.x+v.t else v.y+v.z) = v.l + v.r := by
  rcases v with ⟨u,_,_,_⟩
  cases u <;> simp [x,t,y,z,l,Core.first,Core.last,Core.b,Core.star,Core.h] <;> omega

theorem parity :
    v.x + v.y + v.z + v.t + (if v.core.even then 0 else 1) = 2*v.l := by
  rcases v with ⟨u,_,_,_⟩
  cases u <;> simp [x,t,y,z,l,Core.first,Core.last,Core.b,Core.star,Core.h,Core.even] <;> omega

theorem ceiling : (v.x+v.y+v.z+v.t+1)/2 = v.l := by
  have e := v.parity
  split at e <;> omega

theorem total_length :
    jetLength v.w = tri v.l + tri v.p + tri v.q + tri v.r + v.core.defect := by
  rw [w,weight_length]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  simp only [Nat.mul_add,tri_double]
  rcases v with ⟨u,_,_,_⟩
  cases u <;>
    simp [x,t,y,z,l,Core.first,Core.last,Core.b,Core.star,Core.h,Core.even,Core.defect] <;> ring

end Diagram

end
end EPI.Quartet
