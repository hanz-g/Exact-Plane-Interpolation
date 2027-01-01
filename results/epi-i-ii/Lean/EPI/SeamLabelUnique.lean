import EPI.SeamLabelTag

/-! Every tag occurs in exactly one projective direction. Every fast root has just one tag. -/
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

theorem tag_unique (h : Tagged e D E ρ₁ a₁ b₁ j₁) (l : Tagged e D E ρ₁ a₁ b₁ j₂)
    (p : a₁ ≠ 0 ∨ b₁ ≠ 0) : j₁ = j₂ := by
  obtain ⟨M,k,t⟩ := h
  exact hit_unique (opens e) (point_solves e) p t ((tag_iff k _ _ _).mp l)

theorem tag_direction (h : Tagged e D E ρ₁ a₁ b₁ j₁) (l : Tagged e D E ρ₁ a₂ b₂ j₁) :
    a₁*b₂ = b₁*a₂ := by
  obtain ⟨M,k,t⟩ := h
  exact hit_direction t ((tag_iff k _ _ _).mp l)

theorem tag_complete (h : Reads e D E ρ₁ M) (p : a₁ ≠ 0 ∨ b₁ ≠ 0) :
    ModelPoint D ρ₁ a₁ b₁ ↔ ∃! j, Tagged e D E ρ₁ a₁ b₁ j := by
  rw [h.fast]
  constructor
  · rintro ⟨j,r⟩
    have t : Tagged e D E ρ₁ a₁ b₁ j := ⟨M,h,r⟩
    exact ⟨j,t,fun _ u => tag_unique u t p⟩
  rintro ⟨j,u,_⟩
  exact ⟨j,(tag_iff h _ _ _).mp u⟩

omit [CharZero K] in
theorem tag_all (h : Reads e D E ρ₁ M) (j : Fin 11) :
    ∃ a b, (a ≠ 0 ∨ b ≠ 0) ∧ Tagged e D E ρ₁ a b j ∧ ¬ ModelPoint E ρ₁ a b := by
  obtain ⟨a,b,n,u⟩ := hit_exists (point e) M j
  exact ⟨a,b,n,⟨M,h,u⟩,fun p => hit_ne u n ((h.slow a b).mp p)⟩
end
end EPI.Incidence.Coble.LabelFrame
