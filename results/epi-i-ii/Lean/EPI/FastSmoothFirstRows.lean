import EPI.FastSmoothOldFiber

/-! At the moved mark the auxiliary multiples of j disappear on the normalization. The leading row is the old coordinate line and neither branch has that direction. -/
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

theorem row_origin (h : Jets j f₀ w₁ g₁) (t : w₁ 0 = X 0) :
    fixedRows j f₀ w₁ g₁ 0 = X 0 := by
  have e : g₁ 0 = 0 := ((h 0).short).resolve_right (by simp)
  have b := Seam.leading (translated f₀ w₁)
  rw [translated_poly,pair_slide,mul_zero,add_zero,Seam.leading] at b
  rw [fixedRows,← b,e,mul_zero,sub_zero,t]

theorem row_profile (h : Nodal x₀ j) (b : Seed x₀ w₁ r₀) (f : R K) (g : Levels → R K) :
    atNode x₀ ∘ fixedRows j f w₁ g = profile x₀ f r₀ := by
  rw [profile_planar b.plane]
  funext i
  rw [Function.comp_apply,fixedRows,map_sub,map_mul,h.vanishes,zero_mul,sub_zero,
    Function.comp_apply]

theorem first_cone (l : Nodal x₀ j) (s : z 0 = 0) (i : Fin 2) :
    eval z (strict (0,0) i 2 j) = eval (ray i (z 1)) (top 2 j) := by
  rw [exceptional_value i l.order.1 s,unshift]

theorem first_lead (h : Jets j f₀ w₁ g₁) (t : w₁ 0 = X 0) (i : Fin 2) :
    firstLayer i (fixedRows j f₀ w₁ g₁) 0 = ray i (X 1) 0 := by
  rw [firstLayer,row_origin h t]
  exact line_pull i

end
end EPI.Incidence.Coble.FastSmooth
