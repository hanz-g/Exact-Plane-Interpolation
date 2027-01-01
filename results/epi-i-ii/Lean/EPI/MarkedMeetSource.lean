import EPI.MarkedMeetTangent

/-! The lifted point is an honest affine point away from the entire ten-point configuration. -/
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

theorem source_special (t : At π (markCoordinate p) (markCoordinate p'))
    (l : At π 0 Z) : At π (markCoordinate p) (source p' 1 Z) := by
  intro i
  have k := ((l 0).mul (at_direction l i)).add (t i)
  simpa only [source,Pi.zero_apply,zero_mul,zero_add] using k

theorem different_marks [CharZero K]
    (t : MarkedPair π (site (point e)) v₀)
    (l : At π 0 Z) (r : Z 0 ≠ 0) :
    ∀ i, source (v₀ 0) 1 Z ≠ markCoordinate (v₀ i) := by
  intro i d
  have h := source_special (mark_coord t 0) l
  rw [d] at h
  have b : (0 : Ten) = i := sites_injective e (Prod.ext
    ((h 0).unique (mark_coord t i 0)) ((h 1).unique (mark_coord t i 1)))
  subst i
  exact source_outside _ _ r d

theorem plane_point (b : q ∈ markedIdeal p ^ m) (c : j ∈ markedIdeal p ^ n)
    (r : z 0 ≠ 0) (u : eval z (strict p i m q) = 0) (v : eval z (strict p i n j) = 0)
    (h : ¬ FastSmooth.Tangent z (strict p i m q) (strict p i n j)) :
    eval (source p i z) q = 0 ∧ eval (source p i z) j = 0 ∧
      ¬ FastSmooth.Tangent (source p i z) q j := by
  exact ⟨by rw [strict_value _ _ b,u,mul_zero],by rw [strict_value _ _ c,v,mul_zero],
    fun a => h (pull_tangent b c r u v a)⟩

end
end EPI.Incidence.Coble.MarkedMeet
