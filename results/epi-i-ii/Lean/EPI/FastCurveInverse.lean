import EPI.FastCurveProbe

/-! The two endpoint conditions give divisibility for the entire inverse substitution. This applies before the expected number of layers has been reached. -/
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
theorem divisibility [CharZero K] (e : FieldOfDefinition →+* K)
    (u : Aligned (point e) f) (h : Ends (point e) f W n)
    (l : ∀ i, Trace (point e) S δ (k+i.val) (W i) (Z i)) (a b : K) :
    axis K ^ n ∣ Bridge.atPair (C a) (C b) (Bridge.change (axis K) (-conic K) (polynomial Z)) := by
  let x := point e
  let s := inc (axis K)
  let q := inc (conic K)
  let r := Seam.ratio x
  let D := atNode x f
  let a' := Seam.back x (C a)
  let b' := Seam.back x (C b)
  let A := (s*r + q*D)*a' - (s*D)*b'
  let B := s*b' - q*a'
  have la : Along 2 A := ((u.second (opens e)).times (back_regular e _)).sub
    ((u.first (opens e)).times (back_regular e _))
  have lb : Along 0 B := ((Along.regular _).times (back_regular e _)).sub
    ((Along.regular _).times (back_regular e _))
  have z := (scale_regular e S δ k).mul (h.value la lb)
  have va : r*a' = inc (C a) := by
    unfold a' Seam.back r
    rw [← mul_assoc,mul_inv_cancel₀ (ratio_ne x),one_mul]
  have vb : r*b' = inc (C b) := by
    unfold b' Seam.back r
    rw [← mul_assoc,mul_inv_cancel₀ (ratio_ne x),one_mul]
  have d : A + atNode (point e) f * B = inc (axis K * C a) := by
    rw [map_mul,← va]
    change _ + D*B = s*(r*a')
    unfold A B
    ring
  have y : Seam.ratio (point e) * B = inc (axis K * C b + -conic K * C a) := by
    rw [map_add,map_mul,map_mul,map_neg,← va,← vb]
    change r*B = s*(r*b') + -q*(r*a')
    unfold B
    ring
  rw [zero_add,scaled_pair l,d,y,← map_pair] at z
  rw [pair_change]
  exact along_inc.mp z


end
end EPI.Incidence.Coble.FastCurve
