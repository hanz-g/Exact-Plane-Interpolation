import EPI.SeamLabelIntrinsic

/-! The intrinsic tags meet the old components at the prescribed pairs of preimages. The slow pole meets them at the endpoints. -/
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

structure Located (e : FieldOfDefinition →+* K) (D : Expansion K 11) (E : Expansion K 1)
    (z ν : Fin 2 → K) : Prop where
  center : eval z (residualBase D) = 0
  same : E.base = D.base
  frame : ∃ M, Framed e D E z ν M

omit [CharZero K] in
theorem Located.readable (d : Located e D E z ν) : ∃ M, Reads e D E (residue z) M := by
  obtain ⟨M,h⟩ := d.frame
  exact ⟨M,h.reads d.center d.same⟩

theorem Located.attachment (d : Located e D E z ν) (j : Fin 11) :
    Tagged e D E (residue z) 1 0 j ↔ Parallel ν (parameterAt (point e) (j.castAdd 11)) ∨
      Parallel ν (parameterAt (point e) (j.natAdd 11)) := by
  obtain ⟨M,h⟩ := d.frame
  rw [tag_iff (h.reads d.center d.same),h.seam,← sub_eq_zero,
    attachment_factor (opens e) (point_solves e),mul_eq_zero,parallel_pair,parallel_pair]

theorem Located.label {α : Label} (d : Located e D E z (parameterAt (point e) α)) (j : Fin 11) :
    Tagged e D E (residue z) 1 0 j ↔ bridgeEnd α = j := by
  rw [d.attachment,← at_bridge,parallel_pair,parallel_pair]
  simp [wedge,parameterAt,sub_eq_zero,(opens e).distinct.eq_iff,OnBridge]

omit [CharZero K] in
theorem Located.slow (d : Located e D E z ν) :
    ModelPoint E (residue z) 1 0 ↔ ν 0 = 0 ∨ ν 1 = 0 := by
  obtain ⟨M,h⟩ := d.frame
  rw [(h.reads d.center d.same).slow,FastContacts.Frame.left,mul_one,mul_zero,add_zero,h.axis_eq,
    Cusp.axis,map_mul,eval_X,eval_X,mul_eq_zero]
end
end EPI.Incidence.Coble.LabelFrame
