import EPI.SeamReesChangeTransition

/-! A single normal change simultaneously transports both curve equations. The orders of the two divisors can be different. -/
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

variable {U : Expansion K m} {φ ψ : Plane K →+* Plane K} {ρ : Plane K →+* A}
variable {a₀ b₀ d₀ a₁ b₁ d₁ : Plane K}

variable {S₁ T₁ : Expansion K 11} {S₂ T₂ : Expansion K 1}
variable {s : Bin (Geometric K)} {n₁ n₂ : ℕ}

structure RadialPair (S₁ T₁ : Expansion K 11) (S₂ T₂ : Expansion K 1)
    (w : Fin 2 → PowerSeries K) (i : Fin 2) (n₁ n₂ : ℕ) (b₀ : Plane K) : Prop where
  fast : Transition S₁ T₁ (radial w i) (X 0 ^ 2) b₀ (X 0 ^ n₁)
  slow : Transition S₂ T₂ (radial w i) (X 0 ^ 2) b₀ (X 0 ^ n₂)

theorem together (r : ArcPoint w p p') (b : residualBase S₁ = f)
    (c : residualBase T₁ = strict p i 2 f) (t : f ∈ markedIdeal p ^ 2) (h : regular T₁ z)
    (u : S₂.base = S₁.base) (v : T₂.base = T₁.base)
    (k₁ : genericOf S₁ = q) (l₁ : genericOf T₁ = strict p' i n₁ q) (d₁ : q ∈ markedIdeal p' ^ n₁)
    (k₂ : genericOf S₂ = s) (l₂ : genericOf T₂ = strict p' i n₂ s) (d₂ : s ∈ markedIdeal p' ^ n₂) :
    ∃! j, RadialPair S₁ T₁ S₂ T₂ w i n₁ n₂ j := by
  obtain ⟨j,y,o⟩ := central_factor r b c t
  have a := central_ne h
  refine ⟨j,⟨⟨radial_C ..,y,actual_factor r k₁ l₁ d₁,a⟩,
    ⟨radial_C ..,?_,actual_factor r k₂ l₂ d₂,?_⟩⟩,fun _ g => o _ g.fast.base⟩
  · rw [u,v,y]
  rw [residualBase,v]
  exact a

theorem RadialPair.overlap (r : RadialPair S₁ T₁ S₂ T₂ w i n₁ n₂ b₀)
    (l : IsUnit (ρ (X 0))) (u v : A) :
    let φ := ρ.comp (radial w i)
    let x := ρ (X 0)^2 * u + ρ b₀ * v
    (ModelPoint S₁ φ x v ↔ ModelPoint T₁ ρ u v) ∧
    (ModelPoint S₂ φ x v ↔ ModelPoint T₂ ρ u v) := by
  have k (n : ℕ) : IsUnit (ρ (X 0 ^ n)) := by rw [map_pow];exact l.pow _
  simpa only [map_pow] using And.intro (r.fast.test (u:=u) (v:=v) (k 2) (k _))
    (r.slow.test (u:=u) (v:=v) (k 2) (k _))

end
end EPI.Incidence.Coble.ReesChange
