import EPI.SeamOverlapInverse

/-! The normal ratio undergoes the inverse shear even at the exceptional divisor. No nilpotent can obstruct the round trip. -/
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

variable {b' c' : Inverted K}

theorem Paired.inverse_shear (p : Paired T₁ U₁ T₂ U₂ n₁ n₂ b')
    (q : Paired U₁ T₁ U₂ T₂ n₁ n₂ c') :
    chartMap K (X 1)^2 * b' + exchange K c' = 0 := by
  have e := q.back
  rw [p.fast.base,mul_add,← mul_assoc,← mul_pow,angular_unit,one_pow,one_mul] at e
  apply p.fast.seq.parameter
  linear_combination -e

theorem Paired.reverse (p : Paired T₁ U₁ T₂ U₂ n₁ n₂ b')
    (q : Paired U₁ T₁ U₂ T₂ n₁ n₂ c')
    (e : ρ (X 1)*k = 1) (u : IsUnit (ρ (X 1))) (x y : A) :
    ρ (X 1)^2 * (k^2*x + extend u b' * y) +
      extend (IsUnit.of_mul_eq_one _ (reverse_unit e)) c' * y = x := by
  have t := congrArg (extend u) (p.inverse_shear q)
  rw [map_add,map_mul,map_pow,← RingHom.comp_apply,extend_eq,
    ← RingHom.comp_apply,exchange_lift e,map_zero] at t
  rw [mul_add,← mul_assoc,← mul_pow,e,one_pow,one_mul,add_assoc,
    ← mul_assoc,← add_mul,t,zero_mul,add_zero]

end
end EPI.Incidence.Coble.Overlap
