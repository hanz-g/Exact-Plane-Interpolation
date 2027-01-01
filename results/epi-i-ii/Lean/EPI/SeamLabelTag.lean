import EPI.SeamLabelFirst

/-! An intrinsic tag on the pair of model point functors, independent of every frame choice. -/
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

abbrev Reads (e : FieldOfDefinition →+* K) (D : Expansion K 11) (E : Expansion K 1)
    (ρ : Plane K →+* K) (M : Frame K) :=
  Labels (point e) (ModelPoint D ρ) (ModelPoint E ρ) M

def Tagged (e : FieldOfDefinition →+* K) (D : Expansion K 11) (E : Expansion K 1)
    (ρ : Plane K →+* K) (u v : K) (j : Fin 11) :=
  ∃ M, Reads e D E ρ M ∧ FastContacts.Hit (point e) M u v j

omit [CharZero K] in
theorem Framed.reads (k : Framed e D E z ν M) (p : eval z (residualBase D) = 0)
    (b : E.base = D.base) : Reads e D E (residue z) M := by
  have c : eval z (residualBase E) = 0 := by rw [residualBase,b];exact p
  exact ⟨fun u v => (at_model p u v).trans (k.fast u v),
    fun u v => (at_model c u v).trans (k.slow u v)⟩

theorem tag_iff (h : Reads e D E ρ₁ M) (u v : K) (j : Fin 11) :
    Tagged e D E ρ₁ u v j ↔ FastContacts.Hit (point e) M u v j := by
  refine ⟨?_,fun k => ⟨M,h,k⟩⟩
  rintro ⟨N,k,q⟩
  have t := k.transport h (α:=1) (β:=0) one_ne_zero
    (by simp) (by simp) u v j
  simpa using t.mp q
end
end EPI.Incidence.Coble.LabelFrame
