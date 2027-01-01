import EPI.FastCurveBranches

/-! Removing the common finite-branch powers gives a trace of fixed degree in every layer, independent of the sextic exponent. -/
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
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {S : Finset (Fin 9)} {δ : ℕ}
variable {i : Fin 9} {z : Pairs}
variable {W : Fin (m+1) → R K} {W' : Fin (m+1) → R L}
variable {b' : R L} {b₁ : R K}

variable {k : ℕ} {H₀ : H 3 K}

def Trace (x : Point K) (S : Finset (Fin 9)) (δ n : ℕ) (f p : R K) :=
  p.IsHomogeneous (2*S.card+6*δ) ∧
    inc (cut x S) * inc (V x 0)^δ * atNode x f = Seam.ratio x ^ n * inc p

theorem trace_exists [CharZero K] (e : FieldOfDefinition →+* K)
    (y : atNode (point e) j = 0) (h : Shape a (k+m) δ S)
    (i : Fin (m+1)) (u : f.totalDegree ≤ 6*(k+i.val)+δ)
    (l : ∀ t, t ≠ 0 → ∃ b, f + j*b ∈ markedIdeal (site (point e) t) ^ (ordersOf a t - 2*i.rev.val)) :
    ∃ p, Trace (point e) S δ (k+i.val) f p := by
  obtain ⟨G,r,v⟩ := lift_form u
  obtain ⟨p,b⟩ := restore_finite e y h i r v l
  refine ⟨p,?_,?_⟩
  · apply homogeneous_quotient ((finite_hom _).pow (2*(k+i.val)))
      (pow_ne_zero _ (finite_ne _))
    rw [← b]
    have t := (cut_hom (point e) S).mul (pull_hom (point e) r)
    convert t using 1
    omega
  rw [← v]
  have t := congrArg inc b
  rw [map_mul,← affine_formula _ r,map_mul,map_pow] at t
  have w := inc_ne (chart_ne (point e))
  unfold Seam.ratio
  rw [div_pow,← pow_mul,← pow_mul]
  field_simp
  rw [pow_add] at t
  convert t using 1
  ring

theorem Trace.zero (t : Trace x S δ n f p) : p = 0 ↔ atNode x f = 0 := by
  have y := t.2
  constructor
  · intro h
    rw [h,map_zero,mul_zero] at y
    exact (mul_eq_zero.mp y).resolve_left (mul_ne_zero (inc_ne (cut_ne _ _))
      (pow_ne_zero _ (inc_ne (chart_ne _))))
  intro h
  rw [h,mul_zero] at y
  exact inc_inj (((mul_eq_zero.mp y.symm).resolve_left
    (pow_ne_zero n (ratio_ne _))).trans (map_zero _).symm)

end
end EPI.Incidence.Coble.FastCurve
