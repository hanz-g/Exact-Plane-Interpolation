import EPI.TorsionFilter

/-! The obstruction class survives both multiplication by the special pencil and the higher difference of powers. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T]
  {U V : ℕ → Submodule K T} {x g y : T} {d n r s : ℕ}

def Covers (U V : ℕ → Submodule K T) (g : T) (s : ℕ) :=
  ∀ t ∈ V s, ∃ u ∈ U s, g*u = t

theorem hit_reflect_unit [IsDomain T] (h : Covers U V g s)
    (t : g ≠ 0) (e : Hit V x s (g*y)) : Hit U x s y := by
  obtain ⟨u,a,v,b,p⟩ := e
  obtain ⟨r,i,rfl⟩ := h _ a
  obtain ⟨w,j,rfl⟩ := h _ b
  refine ⟨r,i,w,j,mul_left_cancel₀ t ?_⟩
  rw [mul_sub,mul_left_comm g]
  exact p

theorem Hit.scale (t : Hit U x d y) (c : K) : Hit U x d (c • y) := by
  obtain ⟨u,a,v,b,rfl⟩ := t
  exact ⟨_,(U d).smul_mem c a,_,(U d).smul_mem c b,by rw [smul_sub,mul_smul_comm]⟩

theorem Strict.obstruction [IsDomain T] [CharZero K] (h : Strict U x)
    (l : y ∈ U (d+d)) (o : ¬ Hit U x d y)
    (c : Covers U V (g^n) ((n+1)*d)) (p : g ≠ 0) :
    ¬ Hit V x ((n+1)*d) ((n+1 : K) • ((x^d*g)^n * y)) := by
  intro r
  have j : (n+1:K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have u := r.scale ((n+1 : K)⁻¹)
  rw [inv_smul_smul₀ j,mul_pow,← pow_mul,mul_comm (x^(d*n)),mul_assoc] at u
  have a := hit_reflect_unit c (pow_ne_zero _ p) u
  rw [show (n+1)*d = d+d*n by ring] at a
  exact o (h.reflect_hit l a)

def derivativeSum (n : ℕ) (r s : T) : T :=
  ∑ i ∈ range (n+1), r^i * s^(n-i)

theorem derivative_same (n : ℕ) (r : T) :
    derivativeSum n r r = (n+1) • r^n := by
  have l (i : ℕ) (a : i ∈ range (n+1)) : r^i*r^(n-i)=r^n := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp a))]
  rw [derivativeSum,sum_congr rfl l,sum_const,card_range]

theorem difference (n : ℕ) (r s : T) :
    derivativeSum n r s * (r-s) = r^(n+1)-s^(n+1) := by
  simpa only [derivativeSum,Nat.add_sub_cancel] using geom_sum₂_mul r s (n+1)

end
end EPI.Incidence.Coble.Torsion
