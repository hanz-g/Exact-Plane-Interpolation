import EPI.SeamLabelEndpoint

/-! The two first directions use the slow contact to place the pole, with no division by its vanishing leading row. -/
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

variable [CharZero K] [IsAlgClosed K]
variable {W₀ : Ten → Fin 2 → PowerSeries K}

theorem first_frame (V : Cover Y s) (i : Fin 2) (h : z 0 = 0)
    (p : eval z (residualBase (Y.first i)) = 0) :
    ∃ b M, Represents (SlowContacts.endVector (point e) b) i z ∧
      Framed e (Y.first i) (V.slow.first i) z (branch (point e) (none,b)) M := by
  have n : eval z (SlowContacts.central (V.slow.first i)) = 0 := by
    rw [SlowContacts.central,(V.slow.first_eq i).base]
    exact p
  have w : eval z (SlowContacts.layers (V.slow.first i) 0) = 0 := by
    rw [SlowContacts.layers,Function.comp_apply,(V.slow.first_eq i).leading,eval_X,h]
  have k : SlowContacts.Hit (V.slow.first i) z := ⟨n,w⟩
  obtain ⟨b,r,_⟩ := (V.slow.first_contact _ _).mp (V.slow.transverse k)
  obtain ⟨M,o⟩ := endpoint V r
  refine ⟨b,M,r,from_ruling o ?_⟩
  have a : M.s = 0 := by rw [o.axis_eq];cases b <;> simp [branch,Cusp.axis]
  have j : M.r ≠ 0 := by
    intro u
    exact M.invertible (by rw [a,u,zero_mul,zero_mul,sub_zero])
  intro u v
  change Bridge.atPair u v (fiberAt z (SlowContacts.layers (V.slow.first i))) = 0 ↔ _
  rw [SlowContacts.degree_one,w,zero_mul,zero_add,mul_eq_zero_iff_left (V.slow.coefficient k),
    FastContacts.Frame.left,a,zero_mul,zero_add,mul_eq_zero_iff_left j]
end
end EPI.Incidence.Coble.LabelFrame
