import EPIEllipticTateLineScalarReversal
import EPIEllipticHomogeneousReindexedTest

/-! Scalar inputs on the single period and the linear substitution on the double period. The coefficients have a common positive degree. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

variable {n : ℕ} {x : ℤ} {r : Kˣ} {B : Fin (n+1) → Kˣ → K}

open Homogeneous
variable {N : ℕ} {v : Fin (n+1) → Kˣ → K}


def Inputs (hq : ‖(q : K)‖ < 1) (p a : Kˣ) (N : ℕ) (v : Fin (n+1) → Kˣ → K) : Prop :=
  ∀ i, Represents hq (a⁻¹*p^i.val) N (v i)

def numerator (q p : Kˣ) (v : Fin (n+1) → Kˣ → K) :=
  changeBasis (left q p) (right q p) (-(left q 1)) (-(right q 1)) v

def repSystem (hq : ‖(q : K)‖ < 1) : Homogeneous.System Kˣ (Kˣ → K) where
  has := Represents hq
  zero _ _ h := ⟨h,0,fun _ => map_zero _⟩
  add := by
    rintro _ _ _ _ ⟨hd,f,hf⟩ ⟨_,g,hg⟩
    exact ⟨hd,f+g,fun u => by rw [map_add,hf,hg];rfl⟩
  neg := by
    rintro _ _ _ ⟨hd,f,hf⟩
    exact ⟨hd,-f,fun u => by rw [map_neg,hf];rfl⟩
  mul := fun f g => f.mul g

omit [IsUltrametricDist K] in
theorem Inputs.positive (h : Inputs hq p a N v) : 0 < N := (h 0).choose

omit [IsUltrametricDist K] in
theorem Inputs.double (h : Inputs hq p a N v) (i : Fin (n+1)) :
    Represents (sq_lt hq) ((a⁻¹^2*q^N)/((p^2)⁻¹)^i.val) (2*N) (v i) := by
  have k := (h i).twice
  rw [div_eq_mul_inv,inv_pow (p^2),inv_inv,← pow_mul p,mul_comm 2 i.val,pow_mul p,mul_right_comm]
  rw [mul_pow] at k
  exact k

def weight (q a : Kˣ) (N i : ℕ) := a⁻¹^2*q^N*q^i

theorem Inputs.numerator (h : Inputs hq p a N v) (i : Fin (n+1)) :
    Represents (sq_lt hq) (weight q a N i.val) (2*N+n) (TateLine.numerator q p v i) := by
  have r := right_rep hq p
  rw [mul_comm q] at r
  have u := left_rep hq (1:Kˣ)
  have w := right_rep hq (1:Kˣ)
  simp only [one_pow,inv_one,mul_one] at u w
  exact (repSystem (sq_lt hq)).row_change (by have := h.positive;omega)
    (left_rep hq p) r u w h.double i

end
end EPI.Elliptic.TateLine
