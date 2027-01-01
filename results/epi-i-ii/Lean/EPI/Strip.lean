import EPI.JetRank

/-! The integral form of the open strip in Part I §9 and the signed
change of variables of (13.1). No floating point comparisons are used. -/
namespace EPI.Sextic
set_option autoImplicit false

def Strip (d m : ℤ) : Prop :=
  0 ≤ d ∧ 0 < m ∧ 10*m^2 < d^2 ∧ (d+3)^2 < 10*(m+1)^2

def square (d m : ℤ) := d^2 - 10*m^2
def κ (d m : ℤ) := 10*m - 3*d
def χ (d m : ℤ) := ((d+1)*(d+2) - 10*m*(m+1)) / 2

def r (d m : ℤ) := 19*d - 60*m
def x (d m : ℤ) := 19*m - 6*d
def r₂ (d m : ℤ) := r (r d m) (x d m)
def x₂ (d m : ℤ) := x (r d m) (x d m)
def s (d m : ℤ) := r d m / 6
def remainder (d m : ℤ) := r d m % 6
def h (d m : ℤ) := 2 * s d m
def q (d m : ℤ) := κ d m + s d m
def t (d m : ℤ) := x d m + h d m
def u (d m : ℤ) := h d m - x d m
def p (d m : ℤ) := q d m - 20*x d m

variable {d m e : ℤ}

theorem Strip.above (a : Strip d m) : 3*m < d := by
  obtain ⟨hd,hm,hs,_⟩ := a
  by_contra! w
  nlinarith [mul_nonneg (sub_nonneg.mpr w) (show 0 ≤ 3*m + d by omega)]

theorem Strip.unique (a : Strip d m) (b : Strip e m) : d = e := by
  suffices ∀ y z, Strip y m → Strip z m → z ≤ y by
    exact le_antisymm (this e d b a) (this d e a b)
  intro y z hy hz
  have ht := hy.above
  obtain ⟨_,hm,h₁,_⟩ := hy
  have h₂ := hz.2.2.2
  by_contra! w
  have w' : y+4 ≤ z+3 := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr w') (show 0 ≤ z+3+(y+4) by omega)]

theorem Strip.x_nonneg (a : Strip d m) : 0 ≤ x d m := by
  obtain ⟨hd,hm,_,hb⟩ := a
  unfold x
  by_contra! w
  have h₁ : 0 ≤ 6*(d+3)-19*(m+1) := by omega
  nlinarith [mul_nonneg h₁ (show 0 ≤ 6*(d+3)+19*(m+1) by omega)]

theorem r_positive (hd : 0 ≤ d) (hm : 0 ≤ m) (ha : 10*m^2 < d^2) :
    0 < r d m := by
  unfold r
  by_contra! w
  nlinarith [mul_nonneg (show 0 ≤ 60*m-19*d by omega) (show 0 ≤ 60*m+19*d by omega)]

theorem Strip.r_pos (a : Strip d m) : 0 < r d m :=
  r_positive a.1 a.2.1.le a.2.2.1

variable (d m)

theorem transform : r₂ d m = 721*d - 2280*m ∧ x₂ d m = 721*m - 228*d ∧
    19*r d m + 60*x d m = d ∧ 6*r d m + 19*x d m = m ∧
    κ d m = 3*r d m + 10*x d m := by
  unfold r₂ x₂ κ r x
  omega

theorem norm : square (r d m) (x d m) = square d m := by
  unfold square r x
  ring

theorem Strip.r₂_pos (a : Strip d m) : 0 < r₂ d m := by
  have e := norm d m
  unfold square at e
  exact r_positive a.r_pos.le a.x_nonneg (by have := a.2.2.1;omega)

theorem divisions : r d m = 6*s d m + remainder d m ∧
    d = 6*q d m + remainder d m ∧ r₂ d m = 6*p d m + remainder d m ∧
    0 ≤ remainder d m ∧ remainder d m < 6 ∧
    d/6 = q d m ∧ r₂ d m/6 = p d m ∧ d%6 = remainder d m ∧ r₂ d m%6 = remainder d m := by
  unfold p q s remainder r₂ κ r x
  omega

theorem parameters : t d m = 2*q d m - m ∧ u d m = 2*h d m - t d m ∧
    h d m + 2*p d m - 20*u d m = 6*remainder d m ∧
    u d m - 2*p d m = x₂ d m ∧ q d m = p d m + 20*h d m - 20*u d m ∧
    p d m = 19*s d m + 3*remainder d m - 10*x d m := by
  unfold t u h p q s remainder κ x₂ x r
  omega

theorem position : 2*χ d m = square d m - κ d m + 2 := by
  unfold χ square κ
  have e : (d+1)*(d+2) - 10*m*(m+1) = d^2 - 10*m^2 - (10*m-3*d)+2 := by ring
  rw [e]
  have a : ∀ j : ℤ, j*(j+1)%2 = 0 := by
    intro j
    rcases show j%2 = 0 ∨ j%2 = 1 by omega with h|h <;>
      rw [Int.mul_emod,Int.add_emod,h] <;> decide
  have h₀ : (d^2 - 10*m^2 - (10*m-3*d)+2)%2 = 0 := by
    rw [← e]
    have := a (d+1)
    rw [show d+1+1 = d+2 by ring] at this
    rw [show 10*m*(m+1)=10*(m*(m+1)) by ring]
    omega
  omega

theorem cost : 2*χ d m = 2 + r d m*(r d m-3) - 10*x d m*(x d m+1) := by
  rw [position,← norm d m,(transform d m).2.2.2.2]
  unfold square
  ring

theorem weighted_degree (j : ℤ) :
    h d m + 2*(p d m-j) - 20*max (u d m-2*j) 0 =
      min (h d m + 2*(p d m-j)) (6*remainder d m + 38*j) := by
  have := (parameters d m).2.2.1
  omega

theorem weighted_order (j a b : ℤ) (he : b = a + t d m - 2*j) :
    max 0 (t d m - 2*j) ≤ b ↔ max 0 (u d m - 2*(h d m-j)) ≤ a := by
  have := (parameters d m).2.1
  omega

end EPI.Sextic
