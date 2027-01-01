import EPI.FastCurveLimits

/-! The unique fast equation specializes to a line times a prime power. Factor degrees are rigid even when the old fast system jumps. -/
namespace EPI.Incidence.Coble.FastCurve
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}

theorem split_powers (b : Prime j) (r : IsUnit q)
    (l : f * p = q * j ^ n) :
    ∃ a d, a+d = n ∧ ∃ u v, IsUnit u ∧ IsUnit v ∧
      f = u * j ^ a ∧ p = v * j ^ d := by
  induction n generalizing f p with
  | zero =>
    rw [pow_zero,mul_one] at l
    rw [← l] at r
    obtain ⟨u,v⟩ := IsUnit.mul_iff.mp r
    exact ⟨0,0,rfl,f,p,u,v,by simp,by simp⟩
  | succ n ih =>
    have z : j ∣ f * p := by rw [l,pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    rcases b.dvd_mul.mp z with ⟨t,rfl⟩|⟨t,rfl⟩
    · rw [pow_succ, mul_assoc j,← mul_assoc q, mul_comm (q * _) j] at l
      obtain ⟨a,c,h,u,v,k,g,x,y⟩ := ih (mul_left_cancel₀ b.ne_zero l)
      exact ⟨a+1,c,by omega,u,v,k,g,by rw [x,pow_succ];ring,y⟩
    rw [pow_succ,mul_left_comm f,← mul_assoc q,mul_comm (q * _) j] at l
    obtain ⟨a,c,h,u,v,k,g,x,y⟩ := ih (mul_left_cancel₀ b.ne_zero l)
    exact ⟨a,c+1,by omega,u,v,k,g,x,by rw [y,pow_succ];ring⟩

def Factors (j f p : R K) (m n : ℕ) : Prop :=
  (∃ u, IsUnit u ∧ f = u * j ^ m) ∧ (∃ v, IsUnit v ∧ p = v * (X 0 * j ^ n))

theorem split_line (b : Prime j) (r : IsUnit q)
    (l : f * p = q * (X 0 * j ^ d)) (k : X 0 ∣ p) :
    ∃ m n, m+n = d ∧ Factors j f p m n := by
  obtain ⟨t,rfl⟩ := k
  rw [mul_left_comm f, mul_left_comm q] at l
  obtain ⟨a,c,h,u,v,s,g,x,y⟩ := split_powers b r (mul_left_cancel₀ (X_ne_zero _) l)
  exact ⟨a,c,h,⟨u,s,x⟩,v,g,by rw [y,mul_left_comm]⟩

end
end EPI.Incidence.Coble.FastCurve
