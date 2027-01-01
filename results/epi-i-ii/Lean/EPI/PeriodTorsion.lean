import EPI.PeriodSequence
import Mathlib.Algebra.Field.GeomSum

/-! An elementary replacement for the p-adic logarithm in the non-torsion check. Geometric summation and descent use only reduction modulo p². -/
namespace EPI.Period
noncomputable section
set_option autoImplicit false
variable {S K : Type*} [CommRing S] [IsDomain S] [Field K]

/-- A nonidentity element that reduces to 1 in ℤ/p² cannot be torsion.
The ring need not be complete, local or integrally closed. -/
theorem torsion_free {p : ℕ} (hp : 1 < p) (f : S →+* ZMod (p*p))
    {x : S} (h : f x = 1) (d : x ≠ 1) {n : ℕ} (v : 0 < n) : x^n ≠ 1 := by
  have aux (a : S) (u : f a = 1) (e : a ≠ 1) {k : ℕ} (t : a^k = 1) : p*p ∣ k := by
    have q := geom_sum_mul a k
    rw [t,sub_self] at q
    have y := congrArg f ((mul_eq_zero.mp q).resolve_right (sub_ne_zero.mpr e))
    simp only [map_sum,map_pow,u,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      mul_one,map_zero] at y
    exact (ZMod.natCast_eq_zero_iff k (p*p)).mp y
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w
    have k := dvd_trans (dvd_mul_left p p) (aux x h d w)
    obtain ⟨m,rfl⟩ := k
    have u : 0 < m := Nat.pos_of_mul_pos_left v
    have l : m < p*m := by simpa using Nat.mul_lt_mul_of_pos_right hp u
    rw [Nat.mul_comm,pow_mul] at w
    have e := aux (x^m) (by rw [map_pow,h,one_pow]) (ih m l u) w
    exact (Nat.le_of_dvd (by omega) e).not_gt (by simpa only [one_mul] using (Nat.mul_lt_mul_of_pos_right hp (show 0 < p by omega)))

/-- Local data used in the arithmetic of the elliptic restriction. The
inverse can be any integral representative of the inverse of the sample. -/
structure Place (S K : Type*) [CommRing S] [Field K] (w : K) where
  ι : S →+* K
  inj : Function.Injective ι
  f : S →+* Residue.R
  x : S
  y : S
  unit : x*y=1
  lift : ι x=w
  reduced : f x=Residue.sample

namespace Place

variable {w : K} (u : Place S K w)

include u

omit [IsDomain S] in
theorem nz : w ≠ 0 := by
  have h := congrArg u.ι u.unit
  rw [map_mul,u.lift,map_one] at h
  exact left_ne_zero_of_mul_eq_one h

omit [IsDomain S] in
theorem inverse : u.ι u.y = w⁻¹ := by
  have h := congrArg u.ι u.unit
  rw [map_mul,u.lift,map_one] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

omit [IsDomain S] in
theorem residue_inv : u.f u.y = Residue.recip := by
  have h := congrArg u.f u.unit
  rw [map_mul,u.reduced,map_one] at h
  calc
    u.f u.y = 1*u.f u.y := (one_mul _).symm
    _ = ((Residue.sample:Residue.R)*Residue.recip)*u.f u.y := by rw [Residue.invert]
    _ = _ := by rw [mul_right_comm,h,one_mul]

theorem infinite {n : ℕ} (e : 0 < n) : w^n ≠ 1 := by
  let g := ZMod.castHom (show 13*13 ∣ Residue.modulus by decide) (ZMod (13*13))
  have h : (g.comp u.f) (u.x^3) = 1 := by
    rw [RingHom.comp_apply,map_pow,u.reduced,map_pow,map_natCast]
    decide +kernel
  have d : u.x^3 ≠ 1 := by
    intro k
    have a := congrArg u.f k
    rw [map_pow,u.reduced,map_one] at a
    exact (by decide +kernel : (Residue.sample:Residue.R)^3 ≠ 1) a
  intro v
  apply torsion_free (by decide : 1 < 13) _ h d e
  apply u.inj
  rw [map_pow,map_pow,u.lift,map_one,← pow_mul,Nat.mul_comm,pow_mul,v,one_pow]

end Place

end
end EPI.Period
