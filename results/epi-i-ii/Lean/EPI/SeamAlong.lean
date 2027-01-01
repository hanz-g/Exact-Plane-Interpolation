import EPI.SeamBranches

/-! Order along both axes is measured in the fraction field, allowing denominators prime to the axes. The criterion on polynomials is ordinary divisibility. -/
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

abbrev Rat (K : Type*) [Field K] := FractionRing (Bin K)
abbrev inc {K : Type*} [Field K] : Bin K →+* Rat K := algebraMap _ _

variable {a b : Rat K}

theorem inc_inj : Function.Injective (inc (K:=K)) :=
  IsFractionRing.injective _ _

theorem inc_ne (l : p ≠ 0) : inc p ≠ 0 :=
  mt IsFractionRing.to_map_eq_zero_iff.mp l

def Along (m : ℕ) (a : Rat K) : Prop :=
  ∃ u v : Bin K, IsRelPrime (axis K) u ∧ inc u * a = inc (axis K ^ m * v)

theorem along_inc : Along m (inc p) ↔ axis K ^ m ∣ p := by
  constructor
  · rintro ⟨u,v,z,h⟩
    rw [← map_mul] at h
    exact z.pow_left.dvd_of_dvd_mul_left ⟨v,inc_inj h⟩
  rintro ⟨v,rfl⟩
  exact ⟨1,v,isRelPrime_one_right,by rw [map_one,one_mul]⟩

theorem Along.zero (n : ℕ) : Along n (0 : Rat K) :=
  ⟨1,0,isRelPrime_one_right,by simp⟩

theorem Along.one : Along 0 (1 : Rat K) :=
  ⟨1,1,isRelPrime_one_right,by simp⟩

theorem Along.regular (p : Bin K) : Along 0 (inc p) := along_inc.mpr (by simp)

theorem Along.axis (m : ℕ) : Along m ((inc (Cusp.axis K)) ^ m) := by
  rw [← map_pow];exact along_inc.mpr (dvd_refl _)

theorem Along.weaken (l : Along m a) (i : n ≤ m) : Along n a := by
  obtain ⟨u,v,z,w⟩ := l
  obtain ⟨t,r⟩ := pow_dvd_pow (Cusp.axis K) i
  exact ⟨u,t*v,z,w.trans (by rw [r,mul_assoc])⟩

theorem Along.mul (l : Along m a) (h : Along n b) : Along (m+n) (a*b) := by
  obtain ⟨u,v,z,w⟩ := l
  obtain ⟨s,t,y,r⟩ := h
  refine ⟨u*s,v*t,z.mul_right y,?_⟩
  rw [map_mul,mul_mul_mul_comm,w,r,← map_mul,pow_add,mul_mul_mul_comm]

theorem Along.pow (l : Along m a) (n : ℕ) : Along (m*n) (a^n) := by
  obtain ⟨u,v,z,w⟩ := l
  exact ⟨u^n,v^n,z.pow_right,by rw [map_pow,← mul_pow,w,← map_pow,mul_pow,pow_mul]⟩

theorem Along.add (l : Along m a) (h : Along m b) : Along m (a+b) := by
  obtain ⟨u,v,z,w⟩ := l
  obtain ⟨s,t,y,r⟩ := h
  refine ⟨u*s,s*v+u*t,z.mul_right y,?_⟩
  rw [map_mul,mul_add,mul_comm (inc u),mul_assoc,w,mul_comm (inc s) (inc u),
    mul_assoc (inc u),r,← map_mul,← map_mul,← map_add]
  congr 1
  ring

theorem Along.neg (l : Along m a) : Along m (-a) := by
  obtain ⟨u,v,z,w⟩ := l
  exact ⟨u,-v,z,by rw [mul_neg,w,mul_neg,map_neg]⟩

theorem Along.sub (l : Along m a) (h : Along m b) : Along m (a-b) := by
  rw [sub_eq_add_neg];exact l.add h.neg

end
end EPI.Incidence.Coble.Seam
