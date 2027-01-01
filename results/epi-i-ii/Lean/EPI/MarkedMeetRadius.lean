import EPI.MarkedMeetSlope

/-! The lifted section misses the moving exceptional divisor by the decic tangent test, in every punctured fiber. -/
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

theorem at_direction (l : At π 0 Z) : At π ![0,1] (ray 1 (Z 1)) := by
  intro k
  fin_cases k
  · exact l 1
  · exact Related.one π

theorem nonzero_radius [CharZero K] [IsAlgClosed K]
    (u : MarkedPair π (site (point e)) v₀) (d : NormalPencil π (point e) v₀)
    (b : Actual v₀ slow j') (l : At π 0 Z)
    (h : eval Z (strict (v₀ 0) 1 1 j') = 0) : Z 0 ≠ 0 := by
  intro r
  obtain ⟨μ,ℓ,_,k⟩ := d.one_generator.tangent u b
  have y : μ • j' ∈ markedIdeal (v₀ 0) ^ 1 := (mem_sections.mp k.member).2 0
  have t := (of_coeff k.tangent).val (at_direction l)
  apply away_line k.balance k.linear
  apply specializes_zero t
  rw [← exceptional_value 1 y r,strict_scale 1 (show j' ∈ markedIdeal (v₀ 0) ^ 1 from
    (b.order 0).1),map_mul,h,mul_zero]

end
end EPI.Incidence.Coble.MarkedMeet
