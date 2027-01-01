import EPI.SeamLabelOld

/-! Resolve the normalization parameter at the two exceptional directions of the moving mark. -/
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

theorem endpoint (V : Cover Y s) {b : Bool}
    (d : Represents (SlowContacts.endVector (point e) b) i₀ z) :
    ∃ M, Ruling (point e) (branch (point e) (none,b))
      (fiberAt z (residualRows (Y.first i₀))) M := by
  obtain ⟨h,t,y,d⟩ := d
  have n := Seam.node e V.sextic
  have o (j : Levels) : recentered V.equation V.velocity V.planeRows V.correction j ∈
      markedIdeal (0,0) ^ (1+2*j.val) := (V.center.jets j).remainder
  have p := row_profile n V.seed (direction V.velocity (affine V.equation)) V.correction
  rw [show residualRows (Y.first i₀) = _ from V.centers.first_layers i₀]
  cases b
  · refine endpoint_ruling e V.seed V.aligned p o (ν:=![0,1]) (by simp [Cusp.axis]) h (t:=t) ?_
      (by rw [v_start];exact (opens e).base)
      (by rw [(endpoints_finite _).1];exact pairs_ne e) y
    simpa [Image.U,Image.W,map_ofNat,SlowContacts.endVector] using d
  refine endpoint_ruling e V.seed V.aligned p o (ν:=![1,0]) (by simp [Cusp.axis]) h (t:=t) ?_
    (by rw [v_end];exact one_ne_zero) (by rw [(endpoints_finite _).2];exact one_ne_zero) y
  simpa [Image.U,Image.W,map_ofNat,SlowContacts.endVector] using d
end
end EPI.Incidence.Coble.LabelFrame
