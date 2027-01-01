import EPI.MarkedMeetSource

/-! Existence of a transverse affine section. The two chart coordinates are integral power series with zero initial values, and the radial coordinate is nonzero. -/
namespace EPI.Incidence.Coble.MarkedMeet
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.FastSmooth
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
variable {m : ℕ} {w₀ : Fin 2 → K} {Z₀ : Fin 2 → L}
variable {ζ ξ : Fin 2 → PowerSeries K} {Q : MvPolynomial (Fin n) (PowerSeries K)}
variable {y₁ y₂ : Fin n → PowerSeries K}
open EPI.Incidence.Implicit

variable {Q₁ Q₂ : MvPolynomial (Fin 2) (PowerSeries K)}
variable {q₁ q₂ : R (Geometric K)}
variable {x₀ : Point K} {i : Fin 2} {v₀ : Ten → L × L}
variable {w₂ : Ten → Geometric K × Geometric K}
variable {w₁ r₀ g₁ : Levels → R K} {y₀ : Input → PowerSeries K}

def Crossing (v : Ten → K × K) (f g : R K) (P : Fin 2 → K) :=
  (∀ i, P ≠ markCoordinate (v i)) ∧ eval P f = 0 ∧ eval P g = 0 ∧ ¬ FastSmooth.Tangent P f g

def FirstSection (K : Type*) [Field K] (v : Ten → Geometric K × Geometric K)
    (P : Fin 2 → Geometric K) :=
  ∃ Z, At (standard K) 0 Z ∧ Z 0 ≠ 0 ∧ P = source (v 0) 1 Z

set_option maxRecDepth 6500 in
theorem find_section [CharZero K] [IsAlgClosed K]
    (l : Equation (point e) F)
    (p : MarkedResult (standard K) (point e) w₂ q₁ q₂)
    (t : Coeff (standard K) (X 0 * (affine F)^11) q₁) :
    ∃ P, FirstSection K w₂ P ∧ Crossing w₂ q₁ q₂ P := by
  have b := p.rigid.1.marks
  obtain ⟨c,cn,cs,_,_⟩ := slow_normalize b (affine_sextic e l).1 p.slow_actual
  have a := mark_coord b 0
  rw [first_site] at a
  obtain ⟨Z,h,v,u,k⟩ := center_cross (Seam.node e l)
    (strict_link a (of_coeff t) 23 1) (strict_link a (of_coeff cs) 1 1)
  have w : q₂ ∈ markedIdeal (w₂ 0) ^ 1 := (p.slow_actual.order 0).1
  rw [strict_scale 1 w,map_mul,eval_C] at u
  have j := (mul_eq_zero.mp u).resolve_left cn
  rw [strict_scale 1 w] at k
  have r := nonzero_radius b p.rigid.1.pencil p.slow_actual h j
  exact ⟨_,⟨Z,h,r,rfl⟩,different_marks b h r,
    plane_point (m:=23) ((mem_sections.mp p.fast_mem).2 0) w r v j
      (fun y => k (scaled_tangent y c))⟩

end
end EPI.Incidence.Coble.MarkedMeet
