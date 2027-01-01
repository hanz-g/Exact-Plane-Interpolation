import EPI.FastSmoothReduction

/-! Translate the moving first mark before subtracting 23 factors. The telescoped rows give the same binary stack on both charts, now with orders 1+2i. -/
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

def firstLayer (i : Fin 2) (W : Levels → R K) (r : Levels) :=
  strict (0,0) i (1+2*r.val) (W r)

theorem first_term (l : j ∈ markedIdeal (0,0) ^ 2) (i : Fin 2) (r : Levels)
    (b : w₁ r ∈ markedIdeal (0,0) ^ (1+2*r.val)) :
    blow (0,0) i (w₁ r) * blow (0,0) i j ^ r.rev.val =
      X 0 ^ 23 * (firstLayer i w₁ r * strict (0,0) i 2 j ^ r.rev.val) := by
  have c : (1+2*r.val) + 2*r.rev.val = 23 := by have := BiranII.rev_total r;omega
  rw [strict_factor _ l,strict_factor _ b,mul_pow,← pow_mul,firstLayer,← c,pow_add]
  ring

set_option maxRecDepth 6000 in
theorem first_stack (b : assemble j t w₁ ∈ markedIdeal p ^ 23)
    (l : j ∈ markedIdeal (0,0) ^ 2) (i : Fin 2) (d : shift p j = j + C t * q)
    (k : Family j q p t w₁ g₁) :
    strict p i 23 (assemble j t w₁) =
      stack (strict (0,0) i 2 j) t (firstLayer i (row j q p t w₁ g₁)) := by
  apply mul_left_cancel₀ (pow_ne_zero 23 (X_ne_zero (0 : Fin 2)))
  have s : blow p i (assemble j t w₁) = blow (0,0) i (assemble j t (row j q p t w₁ g₁)) := by
    change polarMap i (shift p _) = polarMap i (shift (0,0) _)
    rw [k.identity d,unshift]
  refine (strict_factor (p:=p) (m:=23) (q:=assemble j t w₁) i b).symm.trans ?_
  rw [s,stack,assemble,eval_poly,eval_poly,map_sum,mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul,map_mul,map_pow,map_pow,blow_C,first_term l i r (k.equations r),mul_assoc]

end
end EPI.Incidence.Coble.FastSmooth
