import EPIPaperISexticOriginalHessianCleared
import Mathlib.RingTheory.Ideal.Operations

/-! Integral, denominator-free second Taylor truncation of the original
Paper I §13.6 equation in the Y₀=1 coordinates. -/
namespace EPIPaperISexticProj

universe u
variable {R : Type u} [CommRing R]

def literalOriginalY0Scalar (u v : R) : R :=
  u^2*v^4 - 62742241*u^5 - v^5 + 64825464*u^3*v - 2083136*u*v^2 - 5277319168

def literalOriginalY0LinearU (u v : R) : R :=
  2*u*v^4 - 5*62742241*u^4 + 3*64825464*u^2*v - 2083136*v^2

def literalOriginalY0LinearV (u v : R) : R :=
  4*u^2*v^3 - 5*v^4 + 64825464*u^3 - 2*2083136*u*v

def literalOriginalY0QuadUU (u v : R) : R :=
  v^4 - 10*62742241*u^3 + 3*64825464*u*v

def literalOriginalY0QuadUV (u v : R) : R :=
  8*u*v^3 + 3*64825464*u^2 - 2*2083136*v

def literalOriginalY0QuadVV (u v : R) : R :=
  6*u^2*v^2 - 10*v^3 - 2083136*u

def literalOriginalY0Quadratic (u v x y : R) : R :=
  literalOriginalY0QuadUU u v*x^2 + literalOriginalY0QuadUV u v*x*y +
    literalOriginalY0QuadVV u v*y^2

private def y0Tail0 (u v x y : R) : R :=
  (-(10*62742241*u^2)) +
  (-(5*62742241*u*x)) +
  (-(62742241*x^2)) +
  64825464*v +
  64825464*y

private def y0Tail1 (u v y : R) : R :=
  4*v^3 +
  6*v^2*y +
  4*v*y^2 +
  y^3 +
  3*64825464*u

private def y0Tail2 (u v y : R) : R :=
  12*u*v^2 +
  8*u*v*y +
  2*u*y^2 +
  (-(2083136))

private def y0Tail3 (u v y : R) : R :=
  4*u^2*v +
  u^2*y +
  (-(10*v^2)) +
  (-(5*v*y)) +
  (-(y^2))

theorem literalOriginalY0Taylor2_mem_cube (I : Ideal R) (u v x y : R)
    (hx : x ∈ I) (hy : y ∈ I) :
    literalOriginalY0Scalar (u+x) (v+y) -
      (literalOriginalY0Scalar u v + literalOriginalY0LinearU u v*x +
        literalOriginalY0LinearV u v*y + literalOriginalY0Quadratic u v x y) ∈ I^3 := by
  have h :
      literalOriginalY0Scalar (u+x) (v+y) -
        (literalOriginalY0Scalar u v + literalOriginalY0LinearU u v*x +
          literalOriginalY0LinearV u v*y + literalOriginalY0Quadratic u v x y) =
      y0Tail0 u v x y*x^3 + y0Tail1 u v y*(x^2*y) +
        y0Tail2 u v y*(x*y^2) + y0Tail3 u v y*y^3 := by
    unfold literalOriginalY0Scalar literalOriginalY0LinearU literalOriginalY0LinearV
      literalOriginalY0Quadratic literalOriginalY0QuadUU literalOriginalY0QuadUV
      literalOriginalY0QuadVV y0Tail0 y0Tail1 y0Tail2 y0Tail3
    ring
  have hxxy : x^2*y ∈ I^3 := by
    rw [show I ^ 3 = I ^ 2 * I from pow_succ I 2]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx 2) hy
  have hxyy : x*y^2 ∈ I^3 := by
    rw [mul_comm x (y^2), show I ^ 3 = I ^ 2 * I from pow_succ I 2]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hy 2) hx
  rw [h]
  exact add_mem
    (add_mem
      (add_mem (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hx 3))
        (Ideal.mul_mem_left _ _ hxxy))
      (Ideal.mul_mem_left _ _ hxyy))
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hy 3))

theorem literalOriginalY0Quadratic_discriminant (u v : R) :
    (literalOriginalY0QuadUV u v)^2 -
      4*(literalOriginalY0QuadUU u v)*(literalOriginalY0QuadVV u v) =
        literalSexticHessDiscriminant u v := by
  unfold literalOriginalY0QuadUU literalOriginalY0QuadUV literalOriginalY0QuadVV
    literalSexticHessDiscriminant literalSexticHessUU literalSexticHessUV literalSexticHessVV
  ring

end EPIPaperISexticProj
