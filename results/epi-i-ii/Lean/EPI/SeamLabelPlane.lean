import EPI.SeamLabelTriangular

/-! Realize the frame on each of the three ordinary charts, with the normalization parameter. -/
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

theorem plane_frame (l : Origins V y₀) (b : s.totalDegree ≤ 6) (i : Patch)
    (h : ¬ OnMark (point e) (vector z i)) (p : eval z (residualBase (swift V i)) = 0) :
    ∃ ν M, ν ≠ 0 ∧ Parallel (vector z i) (Image.atPair (point e) ν) ∧
      Framed e (swift V i) (gentle V i) z ν M := by
  have f := p
  rw [base_eq,dehom_value] at f
  obtain ⟨v,r,q⟩ := V.sextic.surjective (opens e) (point_solves e) f
  obtain ⟨a,j⟩ := ordinary_param e h q r
  obtain ⟨t,g⟩ := q.scale (atPair_ne (opens e) (point_solves e) r)
  have n : t ≠ 0 := fun w => chart_not_zero i z (by rw [g,w,zero_smul])
  obtain ⟨M,k,u⟩ := triangular e V.seed (compare_sheets V.seed g) a (mul_ne_zero n a)
    (mul_ne_zero (pow_ne_zero _ n) (pow_ne_zero _ j))
  rw [← sheet_fiber] at k
  obtain ⟨N,w⟩ := normalized_frame (l.plane b i) (base_ne V i) p k u
  exact ⟨v,N,r,q,w⟩
end
end EPI.Incidence.Coble.LabelFrame
