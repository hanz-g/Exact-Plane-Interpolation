import EPI.SeamCenterMeetSection

/-! At the crossing the ratio in the old chart is forced over every split nilpotent thickening. -/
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

variable {π : A →+* K} {α : K →+* A} {φ : PowerSeries K →+* A}
def On (S : Expansion K m) (π : A →+* K) (φ : PowerSeries K →+* A)
    (r : (Fin 2 → A) × A) : Prop :=
  SeamPoint π 0 (MvPolynomial.map φ S.base) (MvPolynomial.map φ ∘ S.layer)
    (φ PowerSeries.X) r.1 r.2

theorem On.zero {r : (Fin 2 → A) × A} (b : On S π φ r) :
    eval r.1 (MvPolynomial.map φ (whole S)) = 0 := by
  change eval r.1 (MvPolynomial.map φ (assembled S.base S.layer)) = 0
  rw [map_assembled]
  exact over_zero b

theorem unique_ratio (l : MarkedSlice.Thick π α) (h : π.comp φ = PowerSeries.constantCoeff)
    (b : eval 0 (residualBase S) ≠ 0) {x : Fin 2 → A}
    (p : π ∘ x = 0) (e : eval x (MvPolynomial.map φ (whole S)) = 0) :
    ∃! t, On S π φ (x,t) := by
  change eval x (MvPolynomial.map φ (assembled S.base S.layer)) = 0 at e
  rw [map_assembled] at e
  have y : π (φ PowerSeries.X) = 0 := by rw [← RingHom.comp_apply,h,PowerSeries.constantCoeff_X]
  apply LocalDisk.recover l y _ p e
  rw [MvPolynomial.map_map,h]
  exact b

end
end EPI.Incidence.Coble.CenterMeet
