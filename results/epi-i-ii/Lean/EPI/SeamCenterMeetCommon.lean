import EPI.SeamCenterMeetOld

/-! Classify a common special point by its two homogeneous normal coordinates, so the classification works in either chart. -/
namespace EPI.Incidence.Coble.CenterMeet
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

def Common (D : Expansion K 11) (E : Expansion K 1) (z : Fin 2 → K) (a b : K) :=
  (a ≠ 0 ∨ b ≠ 0) ∧ eval z (residualBase D)*b = 0 ∧ hit D z a b ∧ hit E z a b

theorem hit_axis (h : a₀ ≠ 0) :
    hit S z a₀ 0 ↔ eval z (residualRows S 0) = 0 := by
  have r := Bridge.pair_scale (fiber_degree z (residualRows S)) a₀ 1 0
  rw [mul_one,mul_zero,fiber_lead] at r
  rw [hit,r,mul_eq_zero_iff_left (pow_ne_zero _ h)]

theorem Common.center (c : Common D E z a₀ b₀) (n : residualRows E 0 = 1) :
    eval z (residualBase D) = 0 := by
  apply (mul_eq_zero.mp c.2.1).resolve_right
  intro k
  subst b₀
  have a := c.1.resolve_right (not_not.mpr rfl)
  have d := (hit_axis a).mp c.2.2.2
  rw [n,map_one] at d
  exact one_ne_zero d

theorem Origins.off_plane [CharZero K] [IsAlgClosed K]
    (l : Origins V y₀) (b : s.totalDegree ≤ 6) (i : Patch) (h : ¬ OnMark (point e) (vector z i)) :
    ¬ Common (swift V i) (gentle V i) z a₀ b₀ := by
  intro c
  have a : residualRows (gentle V i) 0 = 1 := by
    cases i
    · exact V.more.mainSlow.leading
    · exact V.more.thirdSlow.leading
    exact V.slow.line_eq.leading
  exact l.ordinary b i h (c.center a) _ _ c.1 c.2.2.1 c.2.2.2

theorem Origins.off_old [CharZero K] [IsAlgClosed K] (l : Origins V y₀)
    (r : Fin 9) (i : Fin 2) (h : z 0 = 0) :
    ¬ Common (Y.old r i) (V.slow.old r i) z a₀ b₀ := by
  intro c
  exact l.old_apart r i h (c.center (V.slow.old_eq r i).leading) _ _ c.1 c.2.2.1 c.2.2.2

end
end EPI.Incidence.Coble.CenterMeet
