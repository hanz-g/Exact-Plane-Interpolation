import EPI.FastSmoothDeformation

/-! Every nonzero direction has one of the two slope coordinates in the valuation ring, including directions initially given by a slope with a pole. -/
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

theorem normalize_direction (l : Normalizes π) (z : Z ≠ 0) :
    ∃ (i : Fin 2) (b : K) (B r : L), Related π b B ∧ r ≠ 0 ∧ r • Z = ray i B := by
  obtain ⟨c,v,e,k,w⟩ := l Z z
  obtain ⟨i,t⟩ := Function.ne_iff.mp k
  have a : v i ≠ 0 := t
  have h := (w i).ne a
  let r := (c * Z i)⁻¹ * c
  refine ⟨i,(v i)⁻¹ * v i.rev,(c * Z i)⁻¹ * (c * Z i.rev),r,
    ((w i).inv a).mul (w i.rev),mul_ne_zero (inv_ne_zero h) e,?_⟩
  funext j
  rw [Pi.smul_apply,smul_eq_mul,show r = (c * Z i)⁻¹ * c from rfl,mul_assoc]
  rcases (show j = i ∨ j = i.rev from by fin_cases i <;>fin_cases j <;>decide) with rfl|rfl
  · rw [ray_eq,inv_mul_cancel₀ h]
  rw [ray_rev]

theorem affine_lift (l : Normalizes π) (b : At π z Z) (c : At π z (markCoordinate p'))
    (k : Z ≠ markCoordinate p') :
    ∃ (i : Fin 2) (v : Fin 2 → K) (w : Fin 2 → L),
      v 0 = 0 ∧ At π v w ∧ w 0 ≠ 0 ∧ source p' i w = Z := by
  obtain ⟨i,t,B,r,f,g,h⟩ := normalize_direction l (sub_ne_zero.mpr k)
  have u : r⁻¹ = Z i - markCoordinate p' i := by
    have y := congrFun h i
    rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,ray_eq] at y
    exact inv_eq_of_mul_eq_one_right y
  refine ⟨i,![0,t],![r⁻¹,B],rfl,?_,inv_ne_zero g,?_⟩
  · intro j
    fin_cases j
    · have e := (b i).sub (c i)
      rw [sub_self,← u] at e
      exact e
    exact f
  funext j
  change r⁻¹ * ray i B j + markCoordinate p' j = _
  rw [← h,Pi.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ g,Pi.sub_apply,sub_add_cancel]

end
end EPI.Incidence.Coble.FastSmooth
