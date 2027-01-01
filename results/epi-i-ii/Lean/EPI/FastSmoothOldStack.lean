import EPI.FastSmoothReduction

/-! At an old double point subtract 21 exceptional factors. Term zero contributes one radial factor and all positive layers use their prescribed orders 2i−1. -/
namespace EPI.Incidence.Coble.FastSmooth
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {m : ℕ} {D : Fin (m+1) → H n K} {E : Fin (m+1) → H n L}
variable {t : K} {k : Fin n}
variable {x₀ : Point K} {r₀ w₁ : Levels → R K} {y₀ : Fin 2 → K}
variable {A₀ B₀ C₀ D₀ k₀ k₁ : K} {q₀ Q₀ : Bin K}
variable {w₂ g₂ : Levels → R L} {g₁ : Levels → R K}
variable {old moved : Ten → L × L} {S : Fin 3 → L}
variable {i₀ : Fin 2} {p₁ : K × K} {w₀ v₀ : Fin 2 → K}
variable {t₁ : Deformation π}
variable {k₁₀ : Ten}
variable {j₀ : Levels}

def oldLayer (p : K × K) (i : Fin 2) (W : Levels → R K) (j : Levels) :=
  if j = 0 then X 0 * blow p i (W j) else strict p i (2*j.val-1) (W j)

theorem old_term (l : j ∈ markedIdeal p ^ 2) (i : Fin 2) (r : Levels)
    (b : w₁ r ∈ markedIdeal p ^ (2*r.val-1)) :
    blow p i (w₁ r) * blow p i j ^ r.rev.val =
      X 0 ^ 21 * (oldLayer p i w₁ r * strict p i 2 j ^ r.rev.val) := by
  rw [strict_factor _ l,mul_pow,← pow_mul,oldLayer]
  split
  · next h =>
    subst r
    rw [show 2*(0:Levels).rev.val = 21+1 by decide,pow_succ]
    ring
  next h =>
    have c : (2*r.val-1) + 2*r.rev.val = 21 := by
      have l := BiranII.rev_total r
      have : r.val ≠ 0 := by simpa using h
      omega
    rw [strict_factor _ b,← c,pow_add]
    ring

set_option maxRecDepth 6000 in
theorem old_stack (b : assemble j t w₁ ∈ markedIdeal p ^ 21)
    (l : j ∈ markedIdeal p ^ 2) (i : Fin 2)
    (k : ∀ r : Levels, w₁ r ∈ markedIdeal p ^ (2*r.val-1)) :
    strict p i 21 (assemble j t w₁) = stack (strict p i 2 j) t (oldLayer p i w₁) := by
  apply mul_left_cancel₀ (pow_ne_zero 21 (X_ne_zero (0 : Fin 2)))
  refine (strict_factor (p:=p) (m:=21) (q:=assemble j t w₁) i b).symm.trans ?_
  rw [stack,assemble,eval_poly,eval_poly,map_sum,mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul,map_mul,map_pow,map_pow,blow_C,old_term l i r (k r),mul_assoc]

end
end EPI.Incidence.Coble.FastSmooth
