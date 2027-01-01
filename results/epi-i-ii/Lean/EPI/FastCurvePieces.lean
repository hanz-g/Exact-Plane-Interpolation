import EPI.FastCurveSpecialProduct

/-! A split of the geometric class concentrates the line in just one of the two nonzero limits. -/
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
variable {v₀ : Ten → Geometric K × Geometric K}
variable {M : Type*} [Field M]

def Pieces (π : Place T K L) (v' : Ten → L × L) (j : R K) (a b : Div) : Prop :=
  ∃ m n, m+n = 11 ∧ SpecializesTo π v' a (j ^ m) ∧
    SpecializesTo π v' b (X 0 * j ^ n)

theorem of_factors (h : SpecializesTo π v' a f) (k : SpecializesTo π v' a' p)
    (b : Prime j) (r : IsUnit q) (y : f*p = q * (X 0 * j ^ 11))
    (z : X 0 ∣ p) : Pieces π v' j a a' := by
  obtain ⟨m,n,t,⟨u,l,rfl⟩,v,s,rfl⟩ := split_line b r y z
  exact ⟨m,n,t,remove_unit l h,remove_unit s k⟩

theorem pieces {g : R (Geometric K)} (m : MarkedPair (standard K) v v₀)
    (h : h0 v₀ fast = 1) (y : g ∈ sections v₀ fast)
    (z : Coeff (standard K) (X 0 * j ^ 11) g) (l : Prime j)
    (i : Effective v₀ a) (u : Effective v₀ a') (q : fast = a+a') :
    Pieces (standard K) v₀ j a a' ∨ Pieces (standard K) v₀ j a' a := by
  obtain ⟨f,f',b,c,d⟩ := reduce_section m i
  obtain ⟨p,p',w,r,t⟩ := reduce_section m u
  obtain ⟨k,s⟩ := multiply h y z (mul_ne_zero (X_ne_zero _) (pow_ne_zero _ l.ne_zero))
    c r i.1 u.1 d t q
  have a₁ : k ≠ 0 := fun x => mul_ne_zero b w (s.trans (by rw [x,zero_smul]))
  have a₂ : IsUnit (C k : R K) := (isUnit_iff_ne_zero.mpr a₁).map C
  rw [MvPolynomial.smul_eq_C_mul] at s
  have a₃ : X 0 ∣ f * p := by rw [s]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rcases prime_X.dvd_mul.mp a₃ with j₀|j₀
  · rw [mul_comm f] at s
    exact Or.inr (of_factors ⟨_,r,t⟩ ⟨_,c,d⟩ l a₂ s j₀)
  exact Or.inl (of_factors ⟨_,c,d⟩ ⟨_,r,t⟩ l a₂ s j₀)

end
end EPI.Incidence.Coble.FastCurve
