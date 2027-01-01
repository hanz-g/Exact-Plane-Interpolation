import EPIPaperITwoContactOrders

/-! A pair of arcs agreeing to order n-1 maps to the actual dual numbers:
take the common centre and the difference at order n. -/
namespace EPI.Incidence.Coble.ArcDifference
open Transverse PowerSeries
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] {n : ℕ}

def pairs (K : Type u) [Field K] (n : ℕ) : Subring (PowerSeries K × PowerSeries K) where
  carrier := {p | (X : PowerSeries K)^n ∣ p.2 - p.1}
  zero_mem' := by change _ ∣ (0 : PowerSeries K) - 0; rw [sub_self]; exact dvd_zero _
  one_mem' := by change _ ∣ (1 : PowerSeries K) - 1; rw [sub_self]; exact dvd_zero _
  add_mem' {x y} h g := by
    change (X : PowerSeries K)^n ∣ x.2 + y.2 - (x.1 + y.1)
    rw [add_sub_add_comm]
    exact dvd_add h g
  neg_mem' {x} h := by
    change (X : PowerSeries K)^n ∣ -x.2 - -x.1
    rw [show -x.2 - -x.1 = -(x.2-x.1) by ring]
    exact dvd_neg.mpr h
  mul_mem' {x y} h g := by
    change (X : PowerSeries K)^n ∣ x.2 * y.2 - x.1 * y.1
    rw [show x.2 * y.2 - x.1 * y.1 = (x.2-x.1)*y.2 + x.1*(y.2-y.1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right g _)

abbrev left (K : Type u) [Field K] (n : ℕ) :=
  (RingHom.fst (PowerSeries K) (PowerSeries K)).comp (pairs K n).subtype

abbrev right (K : Type u) [Field K] (n : ℕ) :=
  (RingHom.snd (PowerSeries K) (PowerSeries K)).comp (pairs K n).subtype

theorem agreement (z : pairs K n) : (X : PowerSeries K)^n ∣ right K n z - left K n z := z.property

theorem centre (hn : 0 < n) (z : pairs K n) :
    constantCoeff (right K n z) = constantCoeff (left K n z) := by
  have h := X_pow_dvd_iff.mp (agreement z) 0 hn
  rwa [coeff_zero_eq_constantCoeff,map_sub,sub_eq_zero] at h

def delta (z : pairs K n) : K := coeff n (right K n z - left K n z)

theorem scale (p : PowerSeries K) :
    coeff n (X^n * p) = constantCoeff p := by
  simpa only [zero_add,coeff_zero_eq_constantCoeff] using coeff_X_pow_mul p n 0

theorem product (hn : 0 < n) (z t : pairs K n) :
    delta (z*t) = constantCoeff (left K n z)*delta t + delta z*constantCoeff (left K n t) := by
  obtain ⟨u,hu⟩ := agreement z
  obtain ⟨v,hv⟩ := agreement t
  have he : right K n z * right K n t - left K n z * left K n t =
      X^n * (left K n z * v + u * right K n t) := by
    calc
      _ = left K n z * (right K n t - left K n t) +
          (right K n z - left K n z) * right K n t := by ring
      _ = _ := by rw [hv,hu]; ring
  unfold delta
  rw [map_mul,map_mul,he,hu,hv,scale,scale,scale,map_add,map_mul,map_mul,centre hn t]

def tangent (K : Type u) [Field K] (hn : 0 < n) : pairs K n →+* D K where
  toFun z := ⟨constantCoeff (left K n z),delta z⟩
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp [delta])
  map_one' := TrivSqZeroExt.ext (by simp) (by simp [delta])
  map_add' a b := TrivSqZeroExt.ext (map_add (constantCoeff.comp (left K n)) a b) (by
    change delta (a+b) = delta a + delta b
    unfold delta
    rw [map_add,map_add,add_sub_add_comm,map_add])
  map_mul' a b := TrivSqZeroExt.ext (map_mul (constantCoeff.comp (left K n)) a b) (product hn a b)

end
end EPI.Incidence.Coble.ArcDifference
