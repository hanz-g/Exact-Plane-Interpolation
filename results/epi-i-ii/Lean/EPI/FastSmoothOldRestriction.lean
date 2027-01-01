import EPI.FastSmoothOldDirections

/-! After removing the branch parameter to order 2i−1 the pullback is the i-th bridge coefficient times the corresponding power of the branch unit. The zeroth coefficient vanishes at the finite branches. -/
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
variable {a₀ : Fin 9} {b₀ : Bool} {Y₁ : Bool → Fin 2 → Bin K}
open FastCurve
variable {α : Pairs}

theorem seed_lead (t : Seed x₀ w₁ r₀) : r₀ 0 = Bridge.old x₀ 1 0 := by
  have h := t.plane 0
  rw [t.base] at h
  exact h.unique (Seam.first x₀)

theorem seed_vanish (t : Seed x₀ w₁ r₀) (a : Pairs) :
    eval (Cusp.spot x₀ a) (r₀ 0) = 0 := by
  rw [seed_lead t,Bridge.old,map_mul,← product_linear,map_prod]
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ a) (vanish_self _))

theorem positive_layer (l : Planar x₀ d q q₀) (h : 0 < d) :
    pull x₀ (ValuedArc.form (6*d+1) q) = axis K * Cusp.finite x₀ ^ (2*d-1) * q₀ := by
  apply mul_left_cancel₀ (finite_ne x₀)
  have y : Cusp.finite x₀ ^ (2*d) = Cusp.finite x₀ * Cusp.finite x₀ ^ (2*d-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [sheet_trace l,← pow_mul,y]
  ring

theorem old_restriction (l : Planar x₀ d q q₀) (h : 0 < d)
    (o : q ∈ markedIdeal p ^ (2*d-1)) (k : Factors x₀ p H₀ Y₀)
    (b : Cusp.finite x₀ = H₀ * Q₀) (v : H₀ ≠ 0) :
    jetAlong x₀ H₀ Y₀ (6*d+1) (2*d-1) (shift p q) = axis K * Q₀ ^ (2*d-1) * q₀ := by
  have r := l.2
  obtain ⟨F,g,rfl,_⟩ := r
  have a := k.pullback g o
  have c := positive_layer l h
  rw [recover_form g] at c
  rw [c,b,mul_pow] at a
  apply mul_left_cancel₀ (pow_ne_zero (2*d-1) v)
  rw [← a]
  ring

end
end EPI.Incidence.Coble.FastSmooth
