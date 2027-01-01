import EPI.SeamOverlapUniversal

/-! Reversing the angular chart switch gives the inverse map on the overlap, over every test ring. -/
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

theorem reverse_unit (e : ρ (X 1)*k = 1) : angular ρ k (X 1) * ρ (X 1) = 1 := by
  rw [angular_X]
  exact (mul_comm k _).trans e

def exchange (K : Type*) [Field K] : Inverted K →+* Inverted K :=
  extend (IsUnit.of_mul_eq_one _ (reverse_unit (angular_unit K)))

theorem exchange_eq (K : Type*) [Field K] :
    (exchange K).comp (chartMap K) = angular (chartMap K) (reciprocal K) :=
  extend_eq _

theorem exchange_lift (e : ρ (X 1)*k = 1) (u : IsUnit (ρ (X 1))) :
    (extend u).comp (exchange K) =
      extend (IsUnit.of_mul_eq_one _ (reverse_unit e)) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X (1 : Fin 2) : Plane K))
  change ((extend u).comp (exchange K)).comp (chartMap K) = _
  rw [RingHom.comp_assoc,exchange_eq,angular_map,extend_eq,extend_value e]
  exact (extend_eq _).symm

theorem exchange_involution (K : Type*) [Field K] :
    (exchange K).comp (exchange K) = RingHom.id (Inverted K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X (1 : Fin 2) : Plane K))
  change ((exchange K).comp (exchange K)).comp (chartMap K) = chartMap K
  have h : exchange K (reciprocal K) = chartMap K (X 1) :=
    extend_value (reverse_unit (angular_unit K)) _
  rw [RingHom.comp_assoc,exchange_eq,angular_map,exchange_eq,h,angular_inverse (angular_unit K)]

theorem Paired.back (q : Paired U₁ T₁ U₂ T₂ n₁ n₂ c') :
    chartMap K T₁.base =
      chartMap K (X 1)^2 * angular (chartMap K) (reciprocal K) U₁.base +
        exchange K c' * chartMap K (C PowerSeries.X) := by
  have h := q.generator (reverse_unit (angular_unit K))
    (IsUnit.of_mul_eq_one _ (reverse_unit (angular_unit K)))
  rw [angular_inverse (angular_unit K),angular_C] at h
  exact h

end
end EPI.Incidence.Coble.Overlap
