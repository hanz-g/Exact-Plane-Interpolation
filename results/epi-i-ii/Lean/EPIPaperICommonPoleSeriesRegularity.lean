import EPIPaperICommonPolePowerSeriesBranches
import EPIPaperICommonFirstRankClearedExpansion

/-! I, §7.1. Restrict sections of the four-punctured line and impose regularity in the four branch frames. -/

namespace EPI.FastChain.Pole
noncomputable section
set_option autoImplicit false
open Finset Polynomial
universe u
variable {K : Type u} [Field K] {r s : RatFunc K} {g : K[X]}

section
/-! I, §7.1. Single affine chart away from the four ends. Restriction to the marked open and to the rational function field. -/
variable {b : Fin 3 → K} {A : Type u} [CommRing A] {φ : K[X] →+* A}

def punctures (b : Fin 3 → K) := ∏ j, (X-C (b j))

abbrev OpenLine (b : Fin 3 → K) := Localization.Away (punctures b)

theorem punctures_ne (b : Fin 3 → K) : punctures b ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ _ => X_sub_C_ne_zero _)

theorem punctures_unit (h : ∀ j, IsUnit (φ (X-C (b j)))) : IsUnit (φ (punctures b)) := by
  rw [punctures,map_prod]
  exact IsUnit.prod_iff.mpr (fun j _ => h j)

def transfer (h : IsUnit (φ (punctures b))) : OpenLine b →+* A :=
  IsLocalization.Away.lift _ h

theorem transfer_eq (h : IsUnit (φ (punctures b))) (p : K[X]) :
    transfer h (algebraMap K[X] (OpenLine b) p) = φ p :=
  IsLocalization.Away.lift_eq _ h _

def rational (b : Fin 3 → K) : OpenLine b →+* RatFunc K :=
  transfer (φ := algebraMap K[X] (RatFunc K))
    (isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero (punctures_ne b)))

theorem rational_eq (p : K[X]) :
    rational b (algebraMap K[X] (OpenLine b) p) = rat p :=
  transfer_eq _ _

theorem open_value (h : IsUnit (φ (punctures b))) (y : OpenLine b) :
    Value φ (rational b y) (transfer h y) := by
  obtain ⟨n,p,e⟩ := IsLocalization.Away.surj (punctures b) y
  rw [← map_pow] at e
  refine ⟨p,punctures b ^ n,by rw [map_pow]; exact h.pow n,?_,?_⟩
  · rw [← rational_eq (b:=b),← rational_eq (b:=b),← map_mul,e]
  rw [← transfer_eq h,← transfer_eq h,← map_mul,e]
end

section
/-! I, §7.1. No further finite poles. Restriction is determined by the polynomial coordinate. -/
variable {b : Fin 3 → K} {A : Type u} [CommRing A] {φ : K[X] →+* A}

theorem open_regular (y : OpenLine b) (h : Prime g)
    (off : ∀ j, ¬ g ∣ X-C (b j)) :
    regular g (rational b y) := by
  obtain ⟨n,p,e⟩ := IsLocalization.Away.surj (punctures b) y
  rw [← map_pow] at e
  have u := pow_ne_zero n (punctures_ne b)
  have k : (rational b y).denom ∣ punctures b ^ n := by
    refine (RatFunc.denom_dvd u).mpr ⟨p,(eq_div_iff (RatFunc.algebraMap_ne_zero u)).mpr ?_⟩
    change rational b y * rat _ = rat _
    rw [← rational_eq (b:=b),← rational_eq (b:=b),← map_mul,e]
  intro t
  obtain ⟨j,_,a⟩ := (h.dvd_finsetProd_iff _).mp (h.dvd_of_dvd_pow (t.trans k))
  exact off j a

theorem transfer_unique (h : IsUnit (φ (punctures b))) (ψ : OpenLine b →+* A)
    (a : ∀ p, ψ (algebraMap K[X] (OpenLine b) p) = φ p) :
    ψ = transfer h := by
  apply RingHom.ext
  intro y
  obtain ⟨n,p,e⟩ := IsLocalization.Away.surj (punctures b) y
  rw [← map_pow] at e
  apply (show IsUnit (φ (punctures b ^ n)) by rw [map_pow]; exact h.pow n).mul_left_inj.mp
  rw [← a,← map_mul,e,a,a,← transfer_eq h,← transfer_eq h,← map_mul,e]
end

section
/-! I, §7.1. From a function on the four-punctured line extending in the regular frames to the exact signed orders. -/
variable {b : Fin 3 → K} {n : ℕ} {E : ℤ}

/-- Integral exponents of the four regular frames. Both branches of the
second node use the same cover, and the scalar degree is kept separate. -/
structure Branches where
  index : Fin 3 → ℕ
  pos : ∀ j, index j ≠ 0
  left : Fin 3 → ℕ → ℤ
  last : ℕ → ℤ

def Branches.P (a : Branches) (j : Fin 3) (i : ℕ) := a.left j i / (a.index j:ℤ)
def Branches.R (a : Branches) (i : ℕ) := a.last i / (a.index 2:ℤ)

def Extends (a : Branches) (E : ℤ) (n : ℕ) (y : ℕ → OpenLine b) : Prop :=
  ∀ i, i < n →
    (∀ j, Upstairs (a.left j i) (finiteSeries (a.pos j) (b j) (rational b (y i)))) ∧
      Upstairs (a.index 2 * E + a.last i) (infinitySeries K (a.pos 2) (rational b (y i)))

theorem exponent_range {m : ℕ} (hm : m ≠ 0) (l d : ℤ) :
    (m:ℤ)*(d+l/m) ≤ m*d+l ∧ m*d+l < (m:ℤ)*(d+l/m+1) := by
  have h : 0 < (m:ℤ) := by omega
  have q := (Int.ediv_eq_iff_of_pos (x:=l) h).mp rfl
  rw [mul_add, mul_add, mul_add, mul_one,mul_comm (m:ℤ) (l/m)]
  omega

theorem Extends.orders {a : Branches} {y : ℕ → OpenLine b} (h : Extends a E n y) :
    Orders n b E a.P a.R (fun i => rational b (y i)) := by
  constructor
  · intro i k
    refine ⟨fun _ v => open_regular _ v,fun j => ?_⟩
    have z := exponent_range (a.pos j) (a.left j i) 0
    rw [zero_add,mul_zero,zero_add] at z
    exact finite_upstairs (a.pos j) z.1 z.2 ((h i k).1 j)
  intro i k
  have z := exponent_range (a.pos 2) (a.last i) E
  exact infinity_upstairs (a.pos 2) z.1 z.2 (h i k).2
end

end
end EPI.FastChain.Pole
