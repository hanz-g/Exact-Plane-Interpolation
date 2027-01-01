import EPI.MarkedMeetCharts

/-! Proposition 2.1. The same pair is smooth, prime, and meets in one transverse point. Its section is already defined over the unextended power-series parameter. -/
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

structure Meeting (K : Type*) [Field K] (x : Point K) (v : Ten → Geometric K × Geometric K)
    (f s : R (Geometric K)) (P : Fin 2 → Geometric K) : Prop
    extends SmoothPair (standard K) x v f s where
  section_at_first : FirstSection K v P
  single : Single v fast slow f s P

theorem solution_meeting [CharZero K] [IsAlgClosed K] (m : Model K)
    (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (a : Aligned (point e) (direction z (affine F)))
    (d : Seed (point e) w₁ r₀) (k : Center (point e) (affine F) z w₁ g₁)
    (t : Solution (base (point e) (affine F) z w₁ g₁) y₀) :
    ∃ s P, Meeting K (point e) (marks (genericMap K) y₀) (fastForm (genericMap K) y₀) s P := by
  obtain ⟨s,p⟩ := solution_smooth m e l a d k t
  obtain ⟨P,h,b⟩ := find_section l p.toMarkedResult (t.fast_section k (generic_inj K)).2
  refine ⟨s,P,p,h,b,fun Q f g => ?_⟩
  exact one_point p.slow_actual (p.rigid.1.marks.inj (sites_injective e))
    p.slow_prime p.fast_actual.nonnegative p.fast_mem p.separate.2 FastCurve.numbers.1
    b.1 b.2.2.1 b.2.1 Q g f

theorem geometric_meeting [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P, Meeting K (point e) v f s P := by
  obtain ⟨m⟩ := model_exists K
  obtain ⟨F,z⟩ := sextic (opens e) (point_solves e)
  obtain ⟨_,_,_,_,_,a,d,b,t,_⟩ := simultaneous e z
  exact ⟨_,_,solution_meeting m e z a d b t⟩

theorem complex_meeting :
    ∃ v f s P, Meeting ℂ (Marked.marked ℂ) v f s P := geometric_meeting _

end
end EPI.Incidence.Coble.MarkedMeet
