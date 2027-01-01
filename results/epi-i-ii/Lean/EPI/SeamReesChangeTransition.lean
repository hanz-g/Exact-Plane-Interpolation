import EPI.SeamReesChangeRadial

/-! Transition data for any two plane patches. Composition transports both the center and the section with their exact weights. -/
namespace EPI.Incidence.Coble.ReesChange
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {i : Fin 2} {p : K × K} {z : Fin 2 → K}
variable {w : Fin 2 → PowerSeries K} {p' : Geometric K × Geometric K}
variable {S T : Expansion K m} {q : Bin (Geometric K)} {f : Bin K}

abbrev Plane (K : Type*) [Field K] := Bin (PowerSeries K)

def ModelPoint (S : Expansion K m) (ρ : Plane K →+* A) (x y : A) :=
  Locus S.base (C PowerSeries.X) (Seam.polynomial S.layer) ρ x y

structure Transition (S T : Expansion K m) (φ : Plane K →+* Plane K)
    (a b d : Plane K) : Prop where
  parameter : φ (C PowerSeries.X) = C PowerSeries.X
  base : φ S.base = a * T.base + b * C PowerSeries.X
  curve : φ (whole S) = d * whole T
  smooth : residualBase T ≠ 0

variable {U : Expansion K m} {φ ψ : Plane K →+* Plane K} {ρ : Plane K →+* A}
variable {a₀ b₀ d₀ a₁ b₁ d₁ : Plane K}

theorem Transition.trans (r : Transition S T φ a₀ b₀ d₀) (l : Transition T U ψ a₁ b₁ d₁) :
    Transition S U (ψ.comp φ) (ψ a₀ * a₁) (ψ a₀*b₁ + ψ b₀) (ψ d₀*d₁) := by
  refine ⟨?_,?_,?_,l.smooth⟩
  · rw [RingHom.comp_apply,r.parameter,l.parameter]
  · rw [RingHom.comp_apply,r.base,map_add,map_mul,map_mul,l.base,l.parameter]
    ring
  rw [RingHom.comp_apply,r.curve,map_mul,l.curve,mul_assoc]

theorem Transition.coefficient (r : Transition S T φ a₀ b₀ d₀)
    (l : Transition S T φ a₀ b₁ d₁) : b₀ = b₁ := by
  have h := add_left_cancel (r.base.symm.trans l.base)
  exact mul_right_cancel₀ (C_ne_zero.mpr PowerSeries.X_ne_zero) h

theorem Transition.test (r : Transition S T φ a₀ b₀ d₀)
    (e : IsUnit (ρ a₀)) (g : IsUnit (ρ d₀)) :
    ModelPoint S (ρ.comp φ) (ρ a₀ * u + ρ b₀ * v) v ↔ ModelPoint T ρ u v := by
  have s := of_charts (T:=T) (S:=S) (ψ:=RingHom.id (Plane K))
    (parameter_regular r.smooth) r.parameter rfl r.base r.curve
  have k := s.iff (x:=u) (y:=v) e g
  simp only [Locus,On,Vanishes,formAt,RingHom.id_apply,MvPolynomial.map_id,
    MvPolynomial.map_map,← r.base] at k
  simp only [ModelPoint,Locus,On,Vanishes,RingHom.comp_apply,r.parameter]
  exact k

end
end EPI.Incidence.Coble.ReesChange
