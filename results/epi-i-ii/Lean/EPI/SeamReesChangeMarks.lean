import EPI.SeamReesChangeSimultaneous

/-! The shear for the first radial chart has section weights 23 and 1. At every other mark the two weights are 21 and 2. -/
namespace EPI.Incidence.Coble.ReesChange
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {i : Fin 2} {p : K × K} {z : Fin 2 → K}
variable {w : Fin 2 → PowerSeries K} {p' : Geometric K × Geometric K}
variable {S T : Expansion K m} {q : Bin (Geometric K)} {f : Bin K}

variable {U : Expansion K m} {φ ψ : Plane K →+* Plane K} {ρ : Plane K →+* A}
variable {a₀ b₀ d₀ a₁ b₁ d₁ : Plane K}

variable {S₁ T₁ : Expansion K 11} {S₂ T₂ : Expansion K 1}
variable {s : Bin (Geometric K)} {n₁ n₂ : ℕ}

open Image FastCurve
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {r : Fin 9} {L₀ : Fin 2 → Geometric K}

variable [CharZero K]

theorem first_change (V : Cover Y s) (k : q ∈ sections v₀ fast) (l : s ∈ sections v₀ slow)
    (h : ArcPoint w (site (point e) 0) (v₀ 0)) (i : Fin 2) :
    ∃! b, RadialPair V.more.affineFast (Y.first i) V.more.affineSlow
      (V.slow.first i) w i 23 1 b := by
  have z := V.centers.first_base i
  rw [first_site] at h
  have a : affine V.equation ∈ markedIdeal (site (point e) 0) ^ 2 :=
    (mem_sections.mp (sextic_sections e V.sextic)).2 0
  rw [first_site] at a
  exact together h V.more.main.1 z a (V.checks.first i 0 rfl)
    V.more.mainSlow.base (V.slow.first_eq i).base
    V.more.main.2.2 (Y.at_first i).equation ((mem_sections.mp k).2 0)
    V.more.mainSlow.member (V.slow.first_eq i).member ((mem_sections.mp l).2 0)

set_option maxRecDepth 6100 in
theorem old_change (V : Cover Y s) (k : q ∈ sections v₀ fast) (l : s ∈ sections v₀ slow)
    (h : ArcPoint w (site (point e) (indexOf r)) (v₀ (indexOf r))) (i : Fin 2) :
    ∃! b, RadialPair V.more.affineFast (Y.old r i) V.more.affineSlow
      (V.slow.old r i) w i 21 2 b := by
  have a : affine V.equation ∈ markedIdeal (site (point e) (indexOf r)) ^ 2 :=
    (mem_sections.mp (sextic_sections e V.sextic)).2 _
  have p : q ∈ markedIdeal (v₀ (indexOf r)) ^ 21 := by
    have v := (mem_sections.mp k).2 (indexOf r)
    rw [show ordersOf fast (indexOf r) = 21 by simp [ordersOf,fast,systemClass,index_ne r]] at v
    exact v
  have c : s ∈ markedIdeal (v₀ (indexOf r)) ^ 2 := by
    have v := (mem_sections.mp l).2 (indexOf r)
    rw [show ordersOf slow (indexOf r) = 2 by simp [ordersOf,slow,systemClass,index_ne r]] at v
    exact v
  exact together h V.more.main.1 (V.centers.old_base r i) a (V.checks.old r i 0 rfl)
    V.more.mainSlow.base (V.slow.old_eq r i).base
    V.more.main.2.2 (Y.at_old r i).equation p
    V.more.mainSlow.member (V.slow.old_eq r i).member c

end
end EPI.Incidence.Coble.ReesChange
