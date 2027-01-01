import EPI.SeamPlaneOverlapAny

/-! The normal coordinate computed via the opposite polar chart agrees with the direct affine coordinate. -/
namespace EPI.Incidence.Coble.PlaneOverlap
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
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

variable {c : Inverted K}

theorem mixed_shear
    (p : RadialPair S₁ T₁ S₂ T₂ w i n₁ n₂ b₀)
    (q : RadialPair S₁ U₁ S₂ U₂ w i.rev n₁ n₂ b₁)
    (l : Paired T₁ U₁ T₂ U₂ n₁ n₂ c) :
    chartMap K b₀ = (chartMap K (X 0)*chartMap K (X 1))^2 * c +
      angular (chartMap K) (Overlap.reciprocal K) b₁ := by
  have e := angular_base (angular_unit K) p.fast q.fast
  rw [l.fast.base,mul_add,← mul_assoc,← mul_pow,mul_assoc (chartMap K (X 0)) _ _,
    angular_unit,mul_one] at e
  rw [add_assoc] at e
  have s := add_left_cancel e
  apply sub_eq_zero.mp
  apply l.fast.seq.parameter
  linear_combination s

theorem mixed_coordinates
    (p : RadialPair S₁ T₁ S₂ T₂ w i n₁ n₂ b₀)
    (q : RadialPair S₁ U₁ S₂ U₂ w i.rev n₁ n₂ b₁)
    (l : Paired T₁ U₁ T₂ U₂ n₁ n₂ c)
    (e : ρ (X 1)*k = 1) (d : IsUnit (ρ (X 1))) (x y : A) :
    angular ρ k (X 0)^2 * (k^2*x + extend d c*y) + angular ρ k b₁*y =
      ρ (X 0)^2 * x + ρ b₀*y := by
  have h := congrArg (extend d) (mixed_shear p q l)
  have f (a : Plane K) : extend d (chartMap K a) = ρ a := DFunLike.congr_fun (extend_eq d) _
  rw [f,map_add,map_mul,map_pow,map_mul,f,f,← RingHom.comp_apply (extend d) (angular _ _),
    angular_map,extend_eq,extend_value e] at h
  rw [angular_X,Matrix.cons_val_zero,h,mul_add,← mul_assoc,← mul_pow,mul_assoc (ρ (X 0)),e,mul_one]
  ring

end
end EPI.Incidence.Coble.PlaneOverlap
