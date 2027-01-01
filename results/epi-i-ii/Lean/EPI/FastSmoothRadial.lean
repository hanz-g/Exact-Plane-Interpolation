import EPI.FastSmoothDeformation

/-! The radial derivative of the divided pullback on the exceptional divisor is exactly the next homogeneous piece. This allows a change of exceptional charts without assuming a finite slope. -/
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

theorem radial_cut (i : Fin 2) (m : ℕ) (q : R K) :
    PlaneBlowup.restrict 0 0 (pderiv 0 (cut i m q)) =
      PlaneBlowup.restrict i 1 (top (m+1) q) := by
  rw [PlaneBlowup.cut,map_sum,map_sum,top,homogeneousComponent_apply,map_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  rw [pderiv_mul,pderiv_mul,pderiv_C,zero_mul,zero_add,pderiv_pow,pderiv_pow,pderiv_X_self,
    pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),mul_zero,mul_zero,add_zero,mul_one]
  simp only [map_mul,restrict_C,map_pow,map_natCast,restrict_X,restrict_monomial]
  by_cases r : d.degree = m+1
  · simp [r]
  by_cases u : d.degree ≤ m
  · simp [r,Nat.sub_eq_zero_of_le u]
  simp [r,zero_pow (show d.degree - m - 1 ≠ 0 by omega)]

theorem radial_value (p : K × K) (i : Fin 2) (m : ℕ) (q : R K) (h : w₀ 0 = 0) :
    eval w₀ (pderiv 0 (strict p i m q)) =
      eval (ray i (w₀ 1)) (top (m+1) (shift p q)) := by
  rw [PlaneBlowup.strict,atPoint_eq]
  have r := congrArg (eval w₀) (radial_cut i m (shift p q))
  rw [restrict_value,restrict_value,fixed_self h] at r
  exact r

def BadDirection (m : ℕ) (q : R K) (z : Fin 2 → K) :=
  Singular z (top m q) ∧ eval z (top (m+1) q) = 0

theorem BadDirection.scale (l : BadDirection m q z) (a : K) : BadDirection m q (a • z) := by
    have v : (top m q).IsHomogeneous m := homogeneousComponent_isHomogeneous _ _
    have d : (top (m+1) q).IsHomogeneous (m+1) := homogeneousComponent_isHomogeneous _ _
    exact ⟨⟨by rw [v.eval_smul,l.1.1,mul_zero],fun i => by rw [v.pderiv.eval_smul,l.1.2,mul_zero]⟩,
      by rw [d.eval_smul,l.2,mul_zero]⟩

theorem singular_direction (b : q ∈ markedIdeal p ^ m) (i : Fin 2) (h : w₀ 0 = 0) :
    Singular w₀ (strict p i m q) ↔ BadDirection m (shift p q) (ray i (w₀ 1)) := by
  constructor
  · intro s
    exact ⟨⟨(exceptional_value i b h).symm.trans s.1,exceptional_critical b h s⟩,
      (radial_value p i m q h).symm.trans (s.2 0)⟩
  intro r
  refine ⟨(exceptional_value i b h).trans r.1.1,fun j => ?_⟩
  fin_cases j
  · exact (radial_value p i m q h).trans r.2
  exact (exceptional_partial i b h).trans (r.1.2 _)

end
end EPI.Incidence.Coble.FastSmooth
