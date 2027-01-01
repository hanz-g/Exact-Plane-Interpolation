import EPI.SeamLabelTransitions

/-! The two normal coefficients are determined by the two root tests. All paths with the same endpoints agree. -/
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

omit [CharZero K] in
theorem remove_frame (N : Frame K) {u v s t r : K}
    (l : N.left u v = r*N.left s t) (d : N.right u v = r*N.right s t) :
    u = r*s ∧ v = r*t := by
  unfold FastContacts.Frame.left at l
  unfold FastContacts.Frame.right at d
  constructor
  · apply mul_left_cancel₀ N.invertible
    linear_combination N.t*l - N.r*d
  apply mul_left_cancel₀ N.invertible
  linear_combination N.s*d - N.q*l

theorem Matches.unique (p : Matches D E ρ₁ D' E' ρ₂ a₁ b₁)
    (q : Matches D E ρ₁ D' E' ρ₂ a₂ b₂) (h : Reads e D E ρ₁ M) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨N,k⟩ : ∃ N, Reads e D' E' ρ₂ N := ⟨_,p.inverse.back h⟩
  obtain ⟨r,_,w⟩ := (q.back k).proportional (p.back k) (α:=1) (β:=0)
    one_ne_zero (by simp) (by simp)
  simp only [one_mul,zero_mul,add_zero,left_pre,right_pre] at w
  have g (u v : K) := remove_frame N (w u v).1 (w u v).2
  have y := (g 0 1).2
  rw [mul_one] at y
  subst r
  exact ⟨by simpa using (g 1 0).1,by simpa using (g 0 1).1⟩
end
end EPI.Incidence.Coble.LabelFrame
