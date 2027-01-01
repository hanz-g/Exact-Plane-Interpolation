import EPI.SeamOverlapSimultaneous

/-! All invertible angular coordinates factor through this overlap ring. The radius is regular there even though it need not be a unit. -/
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

abbrev Inverted (K : Type*) [Field K] := Localization.Away (X (1 : Fin 2) : Plane K)
def chartMap (K : Type*) [Field K] := algebraMap (Plane K) (Inverted K)

theorem invertible (K : Type*) [Field K] : IsUnit (chartMap K (X 1)) :=
  IsLocalization.Away.algebraMap_isUnit (X (1 : Fin 2) : Plane K)

def reciprocal (K : Type*) [Field K] : Inverted K := ↑(invertible K).unit⁻¹

theorem angular_unit (K : Type*) [Field K] :
    chartMap K (X 1) * reciprocal K = 1 := (invertible K).mul_val_inv

def extend (u : IsUnit (ρ (X 1))) : Inverted K →+* A := IsLocalization.Away.lift (X 1) u

theorem extend_eq (u : IsUnit (ρ (X 1))) : (extend u).comp (chartMap K) = ρ :=
  RingHom.ext fun a => IsLocalization.Away.lift_eq (X 1) u a

theorem extend_value (e : ρ (X 1)*k = 1) (u : IsUnit (ρ (X 1))) :
    extend u (reciprocal K) = k := by
  apply u.mul_left_cancel
  have l := congrArg (extend u) (angular_unit K)
  rw [map_mul,map_one] at l
  rw [← RingHom.comp_apply,extend_eq] at l
  exact l.trans e.symm

theorem chart_sequence (d : residualBase S ≠ 0) :
    ReesChange.Sequence (chartMap K S.base) (chartMap K (C PowerSeries.X)) :=
  away (parameter_regular d) (X 1) (Inverted K)

theorem radial_sequence (K : Type*) [Field K] :
    ReesChange.Sequence (chartMap K (X 0)) (chartMap K (C PowerSeries.X)) := by
  apply away (r:=X 1)
  apply parameter_regular
  rw [map_X]
  exact X_ne_zero _

theorem radial_regular (K : Type*) [Field K] :
    ∀ z : Inverted K, chartMap K (X 0)*z = 0 → z = 0 := by
  have h : ReesChange.Sequence (1 : Plane K) (X 0) :=
    ⟨fun _ e => (mul_eq_zero.mp e).resolve_left (X_ne_zero _),fun _ l => by simpa using l⟩
  exact (away h (X 1) (Inverted K)).parameter

end
end EPI.Incidence.Coble.Overlap
