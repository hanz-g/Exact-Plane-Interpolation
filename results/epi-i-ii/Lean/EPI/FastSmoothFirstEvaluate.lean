import EPI.FastSmoothFirstClear

/-! Specialization at an endpoint removes the auxiliary degree and rescales the second input by the square of the slope normalization times the fourth power of the chart denominator. -/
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

theorem weights_first (v t : K) (l : 1+2*m ≤ d) :
    v * (v^(d-(1+2*m)) * t^(1+2*m)) * (v^6)^m = v^d * t * (t^2*v^4)^m := by
  have h : v * v^(d-(1+2*m)) * (v^6)^m = v^d * (v^4)^m := by
    rw [← pow_mul,← pow_mul,← pow_succ',← pow_add,← pow_add,
      show d-(1+2*m)+1+6*m=d+4*m by omega]
  rw [pow_add t,pow_one, pow_mul,mul_pow]
  linear_combination t * (t^2)^m * h

theorem eval_row (x : Point K) (a : eval z (axis K) = 0) (h : w₀ 0 = 0)
    (b : ![eval z (Image.U x),eval z (Image.W x)] = t • ray i (w₀ 1))
    (l : 1+2*m ≤ d) (o : q ∈ markedIdeal (0,0) ^ (1+2*m)) :
    let v := eval z (Image.V x 0)
    v * eval z (jetTrace x d (1+2*m) q) * (v^6)^m =
      v^d * t * (t^2*v^4)^m * eval w₀ (strict (0,0) i (1+2*m) q) := by
  dsimp only
  have k : (top (1+2*m) q).IsHomogeneous (1+2*m) := homogeneousComponent_isHomogeneous _ _
  rw [trace_at x z a o d,b,k.eval_smul,exceptional_value i o h,unshift,← weights_first _ t l]
  ring

theorem eval_rows (x : Point K) (a : eval z (axis K) = 0) (h : w₀ 0 = 0)
    (b : ![eval z (Image.U x),eval z (Image.W x)] = t • ray i (w₀ 1))
    (l : 23 ≤ d) (o : ∀ i : Levels, W₀ i ∈ markedIdeal (0,0) ^ (1+2*i.val))
    (u v : K) :
    let c := eval z (Image.V x 0)
    c * eval z (rowsSum x d W₀ (C u) (C v)) =
      c^d * t * atPair u (t^2*c^4*v) (fiberAt w₀ (firstLayer i W₀)) := by
  dsimp only
  rw [rowsSum,map_sum,fiberAt,eval_poly,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  have e := eval_row x a h b (d:=d) (m:=j.val) (by omega) (o j)
  simp only [map_mul,map_pow,eval_C,mul_pow,firstLayer]
  linear_combination u^j.rev.val * v^j.val * e

end
end EPI.Incidence.Coble.FastSmooth
