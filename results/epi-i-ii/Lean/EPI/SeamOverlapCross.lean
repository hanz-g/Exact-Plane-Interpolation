import EPI.SeamOverlapWeights

/-! Transition data in a common overlap ring and the induced equivalence on every ring of test points. -/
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

structure Cross (S T : Expansion K m) (ξ ρ : Plane K →+* A) (a b d : A) : Prop where
  parameter : ξ (C PowerSeries.X) = ρ (C PowerSeries.X)
  base : ξ S.base = a * ρ T.base + b * ρ (C PowerSeries.X)
  curve : ξ (whole S) = d * ρ (whole T)
  seq : ReesChange.Sequence (ρ T.base) (ρ (C PowerSeries.X))
  nonzero : IsUnit a
  multiplier : IsUnit d

theorem Cross.coeff (p : Cross S T ξ ρ a b d) (q : Cross S T ξ ρ a t u) : b = t := by
  have r := add_left_cancel (p.base.symm.trans q.base)
  apply sub_eq_zero.mp
  apply p.seq.parameter
  rw [mul_sub,mul_comm _ b,mul_comm _ t,r,sub_self]

theorem Cross.test (p : Cross S T ξ ρ a b d) (σ : A →+* B) (x y : B) :
    ModelPoint S (σ.comp ξ) (σ a*x + σ b*y) y ↔ ModelPoint T (σ.comp ρ) x y := by
  have s := of_charts (S:=S) (T:=T) p.seq p.parameter rfl p.base p.curve
  have h := s.iff (x:=x) (y:=y) (p.nonzero.map σ) (p.multiplier.map σ)
  simp only [Locus,On,Vanishes,formAt,MvPolynomial.map_map,← p.base] at h
  simp only [ModelPoint,Locus,On,Vanishes,RingHom.comp_apply,p.parameter]
  exact h

theorem Cross.chain (p : Cross S T ξ ρ a b d) {γ : Plane K →+* A}
    (q : Cross T U ρ γ u v t) : Cross S U ξ γ (a*u) (a*v+b) (d*t) := by
  refine ⟨p.parameter.trans q.parameter,?_,?_,q.seq,p.nonzero.mul q.nonzero,
    p.multiplier.mul q.multiplier⟩
  · rw [p.base,q.base,q.parameter]
    ring
  rw [p.curve,q.curve,mul_assoc]

end
end EPI.Incidence.Coble.Overlap
