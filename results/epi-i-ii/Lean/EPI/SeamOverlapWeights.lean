import EPI.SeamOverlapAngle

/-! On the reciprocal overlap the sextic generator changes with weight two, while a curve of multiplicity n changes with weight n. -/
namespace EPI.Incidence.Coble.Overlap
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {i : Fin 2} {p : K × K} {z : Fin 2 → K}
variable {w : Fin 2 → PowerSeries K} {p' : Geometric K × Geometric K}
variable {S T : Expansion K m} {q : Bin (Geometric K)} {f : Bin K}

variable {U : Expansion K m} {φ ψ : Plane K →+* Plane K} {ρ : Plane K →+* A}
variable {a₀ b₀ d₀ a₁ b₁ d₁ : Plane K}

variable {S₁ T₁ : Expansion K 11} {S₂ T₂ : Expansion K 1}
variable {s : Bin (Geometric K)} {n₁ n₂ : ℕ}

open Image FastCurve
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {r : Fin 9} {L₀ : Fin 2 → Geometric K}

variable {t k : A} {ξ : Plane K →+* A}

variable {b₂ : Plane K} {U₁ : Expansion K 11} {U₂ : Expansion K 1}

theorem angular_base (e : ρ (X 1)*k = 1)
    (p : Transition S T (radial w i) (X 0 ^ 2) b₀ d₀)
    (q : Transition S U (radial w i.rev) (X 0 ^ 2) b₁ d₁) :
    ρ (X 0)^2 * ρ T.base + ρ b₀ * ρ (C PowerSeries.X) =
      (ρ (X 0)*ρ (X 1))^2 * angular ρ k U.base + angular ρ k b₁ * ρ (C PowerSeries.X) := by
  have h := DFunLike.congr_fun (angular_equal e w i) S.base
  simp only [RingHom.comp_apply,p.base,q.base,map_add,map_mul,map_pow,angular_X,angular_C,
    Matrix.cons_val_zero] at h
  exact h

theorem angular_curve (e : ρ (X 1)*k = 1)
    (p : Transition S T (radial w i) (X 0 ^ 2) b₀ (X 0^n))
    (q : Transition S U (radial w i.rev) (X 0 ^ 2) b₁ (X 0^n))
    (r : ∀ z : A, ρ (X 0)*z = 0 → z = 0) :
    angular ρ k (whole U) = k^n * ρ (whole T) := by
  apply curve_quotient r e
  have h := DFunLike.congr_fun (angular_equal e w i) (whole S)
  simp only [RingHom.comp_apply,p.curve,q.curve,map_mul,map_pow,angular_X,
    Matrix.cons_val_zero] at h
  exact h

theorem angular_shear (e : ρ (X 1)*k = 1)
    (p : Transition S T (radial w i) (X 0 ^ 2) b₀ d₀)
    (q : Transition S U (radial w i.rev) (X 0 ^ 2) b₁ d₁)
    (l : ReesChange.Sequence (ρ (X 0)) (ρ (C PowerSeries.X))) :
    ∃! c, angular ρ k U.base = k^2 * ρ T.base + c * ρ (C PowerSeries.X) :=
  base_quotient l e (angular_base e p q)

end
end EPI.Incidence.Coble.Overlap
