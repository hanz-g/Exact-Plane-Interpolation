import EPI.SeamCenterMeetFirst

/-! The special crossing is reduced. On the old surface its two equations are the angular and radial coordinate, respectively. -/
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

theorem central_transverse (V : Cover Y s) :
    NodeLocal.Contact 0 (residualRows (Y.first 1) 0) (residualRows (V.slow.first 1) 0) := by
  rw [first_line V,first_radial V]
  change NodeLocal.Contact (0 : Fin 2 → K) (X 1) (X 0)
  constructor <;> simp [Independent,detRows,rowAt]

theorem independent_units {u v : Bin K} (d : NodeLocal.Contact z f g₀)
    (a : eval z u ≠ 0) (b : eval z v ≠ 0) : NodeLocal.Contact z (f*u) (g₀*v) := by
  refine ⟨by rw [map_mul,d.on_base,zero_mul],by rw [map_mul,d.on_lead,zero_mul],?_⟩
  have t : detRows (rowAt z (f*u)) (rowAt z (g₀*v)) =
      detRows (rowAt z f) (rowAt z g₀)*eval z u * eval z v := by
    simp only [detRows,rowAt,pderiv_mul,map_add,map_mul,d.on_base,d.on_lead,zero_mul]
    ring
  rw [Independent,t]
  exact mul_ne_zero (mul_ne_zero d.trans a) b

end
end EPI.Incidence.Coble.CenterMeet
