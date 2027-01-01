import EPI.SeamLabelUnique

/-! Any simultaneous transition carries the intrinsic tag, even when a frame is known on only one side. -/
namespace EPI.Incidence.Coble.LabelFrame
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
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Torsion
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.Moments
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open Image
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {ρ : Plane K →+* A} {k t : A} {S T : Expansion K m}

variable {i j l : Patch} {d : ℕ}

variable {z : Fin 2 → K} {a₀ b₀ : K} {g : Plane K}
variable {D : Expansion K 11} {E : Expansion K 1}

variable {D' : Expansion K 11} {E' : Expansion K 1}
variable {R₀ U : Levels → Bin K} {U' : Levels → Bin (Geometric K)}
variable {j' r' : Bin (Geometric K)}

variable {f g₀ : Bin K} {p : K × K} {r i₀ : Fin 2}

open FastCurve
variable {y₀ : Input → PowerSeries K} {P₀ : Fin 2 → Geometric K}
variable {F₀ : H 3 K} {O : Ten → Geometric K × Geometric K}
variable {X₀ : Fin 2 → Geometric K} {u₀ : Fin 2 → K}
variable {q₀ : Bin (Geometric K)} {c : Geometric K}

variable {J₀ : Ten} {r₀ : Fin 9}

variable {π : A →+* K} {α : K →+* A} {φ : PowerSeries K →+* A}

variable {M N : Frame K} {ν : Fin 2 → K}

variable [CharZero K]
variable {ρ₁ ρ₂ ρ₃ : Plane K →+* K} {a₁ b₁ a₂ b₂ : K}
variable {D₂ : Expansion K 11} {E₂ : Expansion K 1}
variable {j₁ j₂ : Fin 11}

structure Matches (D : Expansion K 11) (E : Expansion K 1) (ρ : Plane K →+* K)
    (D' : Expansion K 11) (E' : Expansion K 1) (ρ' : Plane K →+* K) (a b : K) : Prop where
  unit : a ≠ 0
  roots : ∀ u v,
    (ModelPoint D' ρ' (a*u+b*v) v ↔ ModelPoint D ρ u v) ∧
    (ModelPoint E' ρ' (a*u+b*v) v ↔ ModelPoint E ρ u v)

omit [CharZero K] in
theorem Matches.back (p : Matches D E ρ₁ D' E' ρ₂ a₁ b₁)
    (h : Reads e D' E' ρ₂ N) : Reads e D E ρ₁ (precompose N a₁ b₁ p.unit) :=
  h.pull p.unit (fun u v => (p.roots u v).1.symm) (fun u v => (p.roots u v).2.symm)

omit [CharZero K] in
theorem Matches.inverse (p : Matches D E ρ₁ D' E' ρ₂ a₁ b₁) :
    Matches D' E' ρ₂ D E ρ₁ a₁⁻¹ (-(a₁⁻¹*b₁)) := by
  refine ⟨inv_ne_zero p.unit,fun u v => ?_⟩
  have t := p.roots (a₁⁻¹*u+ -(a₁⁻¹*b₁)*v) v
  rw [show a₁*(a₁⁻¹*u+ -(a₁⁻¹*b₁)*v)+b₁*v = u by
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ p.unit,one_mul,← mul_assoc,mul_neg,
      ← mul_assoc,mul_inv_cancel₀ p.unit];ring] at t
  exact ⟨t.1.symm,t.2.symm⟩

theorem Matches.tag (p : Matches D E ρ₁ D' E' ρ₂ a₁ b₁) (u v : K) (j : Fin 11) :
    Tagged e D E ρ₁ u v j ↔ Tagged e D' E' ρ₂ (a₁*u+b₁*v) v j := by
  constructor
  · intro t
    obtain ⟨M,h,g⟩ := t
    have k := p.inverse.back h
    rw [tag_iff k,← hit_pre _ _ _ p.unit,← tag_iff (p.back k)]
    exact ⟨M,h,g⟩
  rintro ⟨N,k,w⟩
  exact ⟨_,p.back k,(hit_pre ..).mpr w⟩
end
end EPI.Incidence.Coble.LabelFrame
