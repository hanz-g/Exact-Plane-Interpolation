import EPI.FastSmoothFirstEvaluate

/-! An identity of plane jets before either endpoint is chosen. Specialization gives a single nonsingular matrix test for both endpoints. -/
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
variable {s₀ : Data K} {s₁ : Data L} {i : Fin 2}
variable {H₀ : Bin K} {Y₀ : Fin 2 → Bin K}
variable {f₀ : R K} {s t₀ : Rat K} {W₀ : Levels → R K}

theorem integral_rows [CharZero K] (e : FieldOfDefinition →+* K)
    (u : Seed (point e) w₁ r₀) (l : Aligned (point e) f₀)
    (v : Seam.discrepancy (point e) f₀ = axis K * Q₀)
    (p : atNode (point e) ∘ W₀ = profile (point e) f₀ r₀)
    (k : ∀ i, (W₀ i).totalDegree ≤ d)
    (o : ∀ i : Levels, W₀ i ∈ markedIdeal (0,0) ^ (1+2*i.val)) (a b : Bin K) :
    let x := point e
    (Image.V x 0 * Cusp.finite x) * rowsSum x d W₀ a b =
      Image.V x 0 ^ d * transformed x f₀ Q₀ a b := by
  dsimp only
  apply remove_power
  have c := sum_cleared (point e) k o a b
  rwa [p,transformed_fraction e u l v] at c

theorem first_identity [CharZero K] (e : FieldOfDefinition →+* K)
    (u : Seed (point e) w₁ r₀) (l : Aligned (point e) f₀)
    (v : Seam.discrepancy (point e) f₀ = axis K * Q₀)
    (p : atNode (point e) ∘ W₀ = profile (point e) f₀ r₀)
    (o : ∀ i : Levels, W₀ i ∈ markedIdeal (0,0) ^ (1+2*i.val))
    (ax : eval z (axis K) = 0) (h : w₀ 0 = 0)
    (y : ![eval z (Image.U (point e)),eval z (Image.W (point e))] = t • ray i (w₀ 1))
    (nz : eval z (Image.V (point e) 0) ≠ 0) (a b : K) :
    let x := point e
    let c := eval z (Image.V x 0)
    eval z (Cusp.finite x)*t * atPair a (t^2*c^4*b) (fiberAt w₀ (firstLayer i W₀)) =
      atPair (eval z (axis K)*a+eval z (jetTrace x 6 1 f₀)*b)
        (eval z (conic K)*a+eval z Q₀*b) (splitForm x) := by
  dsimp only
  let d := 23 + univ.sup (fun i => (W₀ i).totalDegree)
  have k (i) : (W₀ i).totalDegree ≤ d :=
    le_trans (le_sup (f:=fun i => (W₀ i).totalDegree) (mem_univ i)) (Nat.le_add_left _ _)
  have b₁ := congrArg (eval z) (integral_rows e u l v p k o (C a) (C b))
  simp only [map_mul,map_pow,transformed_eval,eval_C] at b₁
  have b₂ := eval_rows (point e) ax h y (show 23 ≤ d by unfold d;omega) o a b
  apply mul_left_cancel₀ (pow_ne_zero d nz)
  linear_combination b₁ - eval z (Cusp.finite (point e)) * b₂

end
end EPI.Incidence.Coble.FastSmooth
