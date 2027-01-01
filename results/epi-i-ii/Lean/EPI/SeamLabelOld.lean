import EPI.SeamLabelPlane

/-! Identify the frame at each of the eighteen directions using the normalization of the sextic. -/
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

theorem old_frame (l : Origins V y₀) (r : Fin 9) (i : Fin 2)
    (w : z 0 = 0) (p : eval z (residualBase (Y.old r i)) = 0) :
    ∃ b M, Represents (oldVector e r b) i z ∧
      Framed e (Y.old r i) (V.slow.old r i) z (Cusp.spot (point e) (r,b)) M := by
  have h := p
  change eval z (specialBase (Y.old r i)) = 0 at h
  have o : affine V.equation ∈ markedIdeal (site (point e) (indexOf r)) ^ 2 :=
    ((affine_sextic e V.sextic).1.order _).1
  rw [V.centers.old_base,exceptional_value i o w] at h
  obtain ⟨b,Z,t,n,k,u⟩ := old_directions e V.sextic r (ray_ne _ _) h
  obtain ⟨Q,a,v⟩ := finite_simple (opens e) r b
  have f := chart_at e (r,b)
  have d := axis_spot (opens e) (r,b)
  have c := old_comparison e V.seed (indexOf r) (index_ne r) (r,b) n k a u w f
  obtain ⟨M,hM,h₀⟩ := triangular e V.seed c d (mul_ne_zero d n) (div_ne_zero (pow_ne_zero _ v)
    (mul_ne_zero (pow_ne_zero _ f) (pow_ne_zero _ n)))
  obtain ⟨N,y⟩ := normalized_frame (l.old r i) (central_ne (V.checks.old r i z w)) p hM h₀
  rw [numerator_unique k] at u
  exact ⟨b,N,⟨w,t,n,u⟩,y⟩
end
end EPI.Incidence.Coble.LabelFrame
