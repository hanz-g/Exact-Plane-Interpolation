import EPI.TailCover

/-! The integer data of I §11. Floors run from 1 through b. Both parity identities are exact before division. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

def e (d m : ℤ) := 67*d-212*m
abbrev x := EPI.Sextic.x
abbrev χ := EPI.Sextic.χ
abbrev Strip := EPI.Sextic.Strip

def tf (d m a b : ℤ) := e d m + 9*a - b
def ts (d m a b : ℤ) := b - a - x d m
def linearJ (d m n : ℤ) := 73*m - 23*d - 2*n

def floorSum (b : ℤ) (z : ℝ) := ∑ i ∈ range b.toNat, ⌊z + i*z⌋

def fast (d m a j : ℤ) := j - a*(2*e d m+9*a-11)/2
def slow (d m a b j : ℤ) := b*(2*a+2*x d m-b+1)/2 - j
def δ (d m a b : ℤ) := fast d m a 0 + slow d m a b 0

def ell (d m a : ℤ) := d-3*m-4*a
def s (d m a b : ℤ) := 5*d-15*m-14*a-3*b
def κ (d m a b : ℤ) := 10*m-3*d-11*a-b
def index (l f k : ℤ) := 1+l*f-k*(k+1)/2

def τ (a b : ℤ) : ℝ := b/(a:ℝ)
def mass (a b : ℤ) (z : ℝ) := z * τ a b ^ 2
def σ (a b : ℤ) (z : ℝ) := τ a b - mass a b z
def Δ (d m a b : ℤ) (z : ℝ) : ℝ := e d m + (9-mass a b z)*((a:ℝ)-1)/2

theorem parity (i : ℤ) : i*(i+1)%2 = 0 := by
  rcases show i%2 = 0 ∨ i%2 = 1 by omega with h|h <;>
    rw [Int.mul_emod,Int.add_emod,h] <;> decide

theorem fast_double (d m a j : ℤ) :
    2*fast d m a j = 2*j - a*(2*e d m+9*a-11) := by
  rw [fast,show a*(2*e d m+9*a-11) = 9*(a*(a+1))+2*(a*(e d m-10)) by ring]
  have := parity a
  omega

theorem slow_double (d m a b j : ℤ) :
    2*slow d m a b j = b*(2*a+2*x d m-b+1)-2*j := by
  rw [slow,show b*(2*a+2*x d m-b+1) = 2*(b*(a+x d m+1))-b*(b+1) by ring]
  have := parity b
  omega

theorem index_double (l f k : ℤ) : 2*index l f k = 2+2*l*f-k*(k+1) := by
  rw [index,mul_assoc]
  have := parity k
  omega

theorem section_double (d m : ℤ) : 2*χ d m = (d+1)*(d+2)-10*m*(m+1) := by
  rw [χ,EPI.Sextic.position,EPI.Sextic.square,EPI.Sextic.κ]
  ring

theorem split (d m a b j : ℤ) : fast d m a j + slow d m a b j = δ d m a b := by
  unfold δ fast slow
  omega

theorem difference (d m a b : ℤ) :
    χ d m + δ d m a b = index (ell d m a) (s d m a b) (κ d m a b) := by
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  rw [δ,mul_add,mul_add,fast_double,slow_double,index_double,section_double]
  unfold s κ ell x EPI.Sextic.x e
  ring

theorem degrees (d m a b : ℤ) :
    ts d m a b = 3*ell d m a - κ d m a b ∧
    tf d m a b = 14*ell d m a + 4*s d m a b - 11*κ d m a b := by
  unfold ts tf s κ ell x EPI.Sextic.x e
  constructor <;> ring

theorem slow_target (d m a b : ℤ) :
    index (ell d m a) (s d m a b-3) (κ d m a b-1) =
      χ d m + δ d m a b - ts d m a b := by
  rw [difference,(degrees ..).1]
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  rw [mul_sub,index_double,index_double]
  ring

end
end EPI.Tail
