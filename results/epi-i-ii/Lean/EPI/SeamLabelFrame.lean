import EPI.SeamMomentsResult

/-! A single normal coordinate frame labels eleven fast sections and the slow pole. -/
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

structure Framed (e : FieldOfDefinition →+* K) (D : Expansion K 11) (E : Expansion K 1)
    (z ν : Fin 2 → K) (M : Frame K) : Prop extends Labels (point e) (hit D z) (hit E z) M where
  axis_eq : M.s = eval ν (Cusp.axis K)
  quad_eq : M.q = eval ν (conic K)

theorem from_ruling [CharZero K] (o : Ruling (point e) ν (fiberAt z (residualRows D)) M)
    (p : ∀ a b, hit E z a b ↔ M.left a b = 0) : Framed e D E z ν M := by
  refine ⟨⟨?_,p⟩,o.axis_eq,o.quad_eq⟩
  intro a b
  obtain ⟨k,l,r,s,h⟩ := o.formula
  rw [hit,← split_hits (opens e),← mul_eq_zero_iff_left r,h,mul_eq_zero_iff_left s]

theorem Framed.seam (k : Framed e D E z ν M) (i : Fin 11) :
    Hit (point e) M 1 0 i ↔ eval ν (conic K) = parameters (point e) i * eval ν (Cusp.axis K) := by
  simp only [FastContacts.Hit,FastContacts.Frame.left,FastContacts.Frame.right,mul_one,mul_zero,add_zero,k.axis_eq,k.quad_eq]
end
end EPI.Incidence.Coble.LabelFrame
