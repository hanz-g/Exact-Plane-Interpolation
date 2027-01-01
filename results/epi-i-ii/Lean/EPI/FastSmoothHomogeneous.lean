import EPI.FastSmoothOpen

/-! Homogenizing each term with the prescribed weights gives the full ternary degree-67 equation, so specialization on the line at infinity loses no points. -/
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

theorem stack_degree (l : F.IsHomogeneous 6) (t : K) (W : Levels → R K) :
    (stack F t (sheets W)).IsHomogeneous 67 := by
  rw [stack,eval_poly]
  apply IsHomogeneous.sum
  intro i _
  have p := ((form_degree (6*i.val+1) (W i)).mul (l.pow i.rev.val)).mul
    ((isHomogeneous_C (Fin 3) t).pow i.val)
  have y := BiranII.rev_total i
  rw [show 6*i.val + 1 + 6*i.rev.val + 0*i.val = 67 by omega] at p
  exact p

theorem form_stack (l : j.totalDegree ≤ 6) (t : K)
    (v : ∀ i, (w₁ i).totalDegree ≤ 6*i.val+1) :
    ValuedArc.form 67 (assemble j t w₁) = stack (ValuedArc.form 6 j) t (sheets w₁) := by
  apply affine_unique (form_degree ..) (stack_degree (form_degree ..) _ _)
  rw [affine_form (Seam.stack_degree l v),stack,assemble,eval_poly,eval_poly,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_mul,map_pow,map_pow,sheets,affine_form l,affine_form (v i)]
  simp [affine]

theorem sheet_link (l : ∀ i, Coeff π (w₁ i) (w₂ i)) (i : Levels) :
    Linked π (sheets w₁ i) (sheets w₂ i) :=
  (of_coeff (l i)).forms _

end
end EPI.Incidence.Coble.FastSmooth
