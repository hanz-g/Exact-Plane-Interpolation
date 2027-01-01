import EPI.FastSmoothFirstIdentity

/-! Finite roots in either exceptional chart above the displaced mark are simple. The only denominator required is the fourth power of the affine chart unit times a nonzero change of ray. -/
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

theorem rescaled_simple [CharZero K] (e : FieldOfDefinition →+* K)
    (v : A₀*D₀ - B₀*C₀ ≠ 0) (n : t ≠ 0)
    (l : ∀ a b, k₀ * atPair a (t*b) q₀ =
      atPair (A₀*a+B₀*b) (C₀*a+D₀*b) (splitForm (point e))) : SimpleFinite q₀ := by
  have c : A₀*(D₀*t⁻¹) - (B₀*t⁻¹)*C₀ ≠ 0 := by
    rw [show A₀*(D₀*t⁻¹) - B₀*t⁻¹*C₀ = (A₀*D₀ - B₀*C₀)*t⁻¹ by ring]
    exact mul_ne_zero v (inv_ne_zero n)
  apply simple_test e (k₀:=k₀) c one_ne_zero
  intro a b
  rw [one_mul,mul_assoc B₀,mul_assoc D₀,← l,mul_inv_cancel_left₀ n]

theorem first_simple [CharZero K] (e : FieldOfDefinition →+* K)
    (u : Seed (point e) w₁ r₀) (l : Aligned (point e) f₀)
    (p : atNode (point e) ∘ W₀ = profile (point e) f₀ r₀)
    (o : ∀ i : Levels, W₀ i ∈ markedIdeal (0,0) ^ (1+2*i.val))
    (ax : eval z (axis K) = 0) (h : w₀ 0 = 0)
    (y : ![eval z (Image.U (point e)),eval z (Image.W (point e))] = t • ray i (w₀ 1))
    (nz : eval z (Image.V (point e) 0) ≠ 0) (a : eval z (Cusp.finite (point e)) ≠ 0)
    (b : t ≠ 0) : SimpleFinite (fiberAt w₀ (firstLayer i W₀)) := by
  obtain ⟨Q,v⟩ := l.divisible
  exact rescaled_simple e ((determinant v z).symm ▸ pow_ne_zero 2 a)
    (mul_ne_zero (pow_ne_zero 2 b) (pow_ne_zero 4 nz)) (first_identity e u l v p o ax h y nz)

end
end EPI.Incidence.Coble.FastSmooth
