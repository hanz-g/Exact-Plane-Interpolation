import EPI.SeamOverlapCancel

/-! The reciprocal chart change on the actual polynomial blowup, for arbitrary moving centers and arbitrary coefficient rings. -/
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

def angular (ρ : Plane K →+* A) (k : A) : Plane K →+* A :=
  eval₂Hom (ρ.comp C) ![ρ (X 0)*ρ (X 1),k]

theorem angular_C (ρ : Plane K →+* A) (k : A) (a : PowerSeries K) :
    angular ρ k (C a) = ρ (C a) := eval₂Hom_C ..

theorem angular_X (ρ : Plane K →+* A) (k : A) (i : Fin 2) :
    angular ρ k (X i) = ![ρ (X 0)*ρ (X 1),k] i := eval₂Hom_X' ..

theorem angular_inverse (r : ρ (X 1)*k = 1) :
    angular (angular ρ k) (ρ (X 1)) = ρ := by
  ext i
  · simp only [RingHom.comp_apply,angular_C]
  rw [angular_X,angular_X,angular_X]
  fin_cases i
  · simp [mul_assoc,r]
  rfl

theorem angular_map (ρ : Plane K →+* A) (σ : A →+* B) (k : A) :
    σ.comp (angular ρ k) = angular (σ.comp ρ) (σ k) := by
  ext i
  · simp only [RingHom.comp_apply,angular_C]
  fin_cases i <;> simp [angular_X]

theorem angular_equal (r : ρ (X 1)*k = 1) (w : Fin 2 → PowerSeries K) (i : Fin 2) :
    ρ.comp (radial w i) = (angular ρ k).comp (radial w i.rev) := by
  ext j
  · simp only [RingHom.comp_apply,radial_C,angular_C]
  rw [RingHom.comp_apply,radial_X,RingHom.comp_apply,radial_X,map_add,map_add,angular_C]
  fin_cases i <;> fin_cases j <;> simp [PlaneBlowup.ray,angular_X,mul_assoc,r]

end
end EPI.Incidence.Coble.Overlap
