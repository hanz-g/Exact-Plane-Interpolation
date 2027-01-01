import EPI.FastCurveTrace

/-! An endpoint calculation for a factor of arbitrary degree. Unlike the full plane system this permits an excess prescribed order at both ends. -/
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
variable {Z : Fin (m+1) → R K} {α β : Seam.Rat K}

def Ends (x : Point K) (f : R K) (W : Fin (m+1) → R K) (d : ℕ) : Prop :=
  ∀ i, Along (d-2*i.rev.val) (atNode x (translated f W i))

theorem Ends.value (h : Ends x f W d) (a : Along 2 α) (b : Along 0 β) :
    Along d (Bridge.atPair α β (polynomial (atNode x ∘ translated f W))) := by
  rw [eval_poly]
  apply Along.sum
  intro i _
  have u := (h i).mul (a.pow i.rev.val)
  exact (u.weaken (by omega)).times (by simpa only [zero_mul] using b.pow i.val)

def scale (x : Point K) (S : Finset (Fin 9)) (δ k : ℕ) :=
  inc (cut x S) * inc (V x 0)^δ * (Seam.ratio x)⁻¹ ^ k

theorem scale_regular (e : FieldOfDefinition →+* K) (S : Finset (Fin 9)) (δ k : ℕ) :
    Along 0 (scale (point e) S δ k) := by
  have w := (Along.regular (cut (point e) S)).mul
    ((Along.regular (V (point e) 0)).pow δ)
  simpa only [scale,zero_mul,add_zero] using w.mul ((ratio_inverse e).pow k)

theorem scaled_pair (h : ∀ i, Trace x S δ (k+i.val) (W i) (Z i))
    (f : R K) (α β : Seam.Rat K) :
    scale x S δ k * Bridge.atPair α β (polynomial (atNode x ∘ translated f W)) =
      Bridge.atPair (α+atNode x f*β) (Seam.ratio x*β) (MvPolynomial.map inc (polynomial Z)) := by
  rw [translated_map,translated_eval,polynomial_map,eval_poly,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [scale,Function.comp_apply,mul_pow]
  have u := (h i).2
  rw [pow_add] at u
  rw [← mul_assoc,← mul_assoc,← mul_assoc,mul_right_comm _ _ (atNode x (W i)),u]
  rw [mul_right_comm _ (inc (Z i)),mul_right_comm _ (Seam.ratio x ^ i.val),
    inv_pow,mul_inv_cancel₀ (pow_ne_zero _ (ratio_ne x))]
  ring

end
end EPI.Incidence.Coble.FastCurve
