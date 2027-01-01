import EPI.SeamOverlapCross

/-! The two shears on a reciprocal overlap agree identically, including the locus of zero radius. -/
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

structure Opposite (T₁ U₁ : Expansion K 11) (T₂ U₂ : Expansion K 1)
    (ρ : Plane K →+* A) (k b : A) (n₁ n₂ : ℕ) : Prop where
  fast : Cross U₁ T₁ (angular ρ k) ρ (k^2) b (k^n₁)
  slow : Cross U₂ T₂ (angular ρ k) ρ (k^2) b (k^n₂)

theorem swap (e : ρ (X 1)*k = 1)
    (p : RadialPair S₁ T₁ S₂ T₂ w i n₁ n₂ b₀)
    (q : RadialPair S₁ U₁ S₂ U₂ w i.rev n₁ n₂ b₁)
    (r : ∀ z : A, ρ (X 0)*z = 0 → z = 0)
    (l : ReesChange.Sequence (ρ (X 0)) (ρ (C PowerSeries.X)))
    (j : ReesChange.Sequence (ρ T₁.base) (ρ (C PowerSeries.X)))
    (a : T₂.base = T₁.base) (d : U₂.base = U₁.base) :
    ∃! b, Opposite T₁ U₁ T₂ U₂ ρ k b n₁ n₂ := by
  obtain ⟨b,g,_⟩ := angular_shear e p.fast q.fast l
  have t : IsUnit k := isUnit_iff_exists_inv.mpr ⟨_,(mul_comm ..).trans e⟩
  have y : Opposite T₁ U₁ T₂ U₂ ρ k b n₁ n₂ :=
    ⟨⟨angular_C ..,g,angular_curve e p.fast q.fast r,j,t.pow _,t.pow _⟩,
      ⟨angular_C ..,by rw [a,d];exact g,angular_curve e p.slow q.slow r,
        by rw [a];exact j,t.pow _,t.pow _⟩⟩
  exact ⟨b,y,fun _ h => h.fast.coeff y.fast⟩

theorem Opposite.test (p : Opposite T₁ U₁ T₂ U₂ ρ k b n₁ n₂)
    (σ : A →+* B) (x y : B) :
    let g := σ.comp (angular ρ k)
    let f := σ.comp ρ
    let x' := σ k ^ 2 * x + σ b*y
    (ModelPoint U₁ g x' y ↔ ModelPoint T₁ f x y) ∧
    (ModelPoint U₂ g x' y ↔ ModelPoint T₂ f x y) := by
  simpa only [map_pow] using And.intro (p.fast.test σ x y) (p.slow.test σ x y)

end
end EPI.Incidence.Coble.Overlap
