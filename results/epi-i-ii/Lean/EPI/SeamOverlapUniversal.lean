import EPI.SeamOverlapRing

/-! All test points on an angular overlap satisfy the simultaneous change formula. This includes infinitesimal points with nonunit radius. -/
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

def Paired (T₁ U₁ : Expansion K 11) (T₂ U₂ : Expansion K 1)
    (n₁ n₂ : ℕ) (b : Inverted K) :=
  Opposite T₁ U₁ T₂ U₂ (chartMap K) (reciprocal K) b n₁ n₂

theorem paired (p : RadialPair S₁ T₁ S₂ T₂ w i n₁ n₂ b₀)
    (q : RadialPair S₁ U₁ S₂ U₂ w i.rev n₁ n₂ b₁)
    (a : T₂.base = T₁.base) (d : U₂.base = U₁.base) :
    ∃! b, Paired T₁ U₁ T₂ U₂ n₁ n₂ b :=
  swap (angular_unit K) p q (radial_regular K) (radial_sequence K)
    (chart_sequence p.fast.smooth) a d

theorem Paired.test {b : Inverted K} (p : Paired T₁ U₁ T₂ U₂ n₁ n₂ b)
    (e : ρ (X 1)*k = 1) (u : IsUnit (ρ (X 1))) (x y : A) :
    let ξ := angular ρ k
    let x' := k^2*x + extend u b*y
    (ModelPoint U₁ ξ x' y ↔ ModelPoint T₁ ρ x y) ∧
    (ModelPoint U₂ ξ x' y ↔ ModelPoint T₂ ρ x y) := by
  have h := Opposite.test p (extend u) x y
  dsimp only at h ⊢
  rwa [angular_map,extend_eq,extend_value e] at h

theorem Paired.generator {b : Inverted K} (p : Paired T₁ U₁ T₂ U₂ n₁ n₂ b)
    (e : ρ (X 1)*k = 1) (u : IsUnit (ρ (X 1))) :
    angular ρ k U₁.base = k^2 * ρ T₁.base + extend u b * ρ (C PowerSeries.X) := by
  have l (x : Plane K) : extend u (chartMap K x) = ρ x := DFunLike.congr_fun (extend_eq u) _
  have h := congrArg (extend u) p.fast.base
  rw [← RingHom.comp_apply,angular_map,extend_eq,extend_value e,map_add,map_mul,map_mul,
    map_pow,extend_value e,l,l] at h
  exact h

end
end EPI.Incidence.Coble.Overlap
