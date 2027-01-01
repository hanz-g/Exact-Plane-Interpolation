import EPI.SeamPlaneOverlapCocycle

/-! No leading sextic disappears in any of the three charts. In the last two charts one can test regularity at an unmarked point at infinity. -/
namespace EPI.Incidence.Coble.PlaneOverlap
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
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open Image
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {ρ : Plane K →+* A} {k t : A} {S T : Expansion K m}

variable {i j l : Patch} {d : ℕ}

variable [CharZero K]

theorem no_mark (e : FieldOfDefinition →+* K) {z : Fin 3 → K}
    (a : z 0 = 0) (n : z ≠ 0) : ¬ OnMark (point e) z := by
  intro p
  obtain ⟨j,d⟩ := mark_cover e z p
  apply n
  funext i
  have b := d i 0
  simpa [planePoint,a] using b

theorem base_ne [IsAlgClosed K] (V : Cover Y s) (i : Patch) :
    residualBase (swift V i) ≠ 0 := by
  cases i
  · rw [base_eq,front]
    exact (affine_sextic e V.sextic).1.nz
  · exact central_ne (regular_of_realizes V.more.third
      (middle_regular e V.seed V.sextic (z:=0)
        (no_mark e rfl (plane_nonzero (.center 0)))))
  · exact central_ne (V.checks.plane 0 (no_mark e rfl (plane_nonzero (.back 0))))

theorem plane_sequence [IsAlgClosed K] (V : Cover Y s) (i : Patch) (d : Plane K) :
    let ρ := algebraMap (Plane K) (Localization.Away d)
    ReesChange.Sequence (ρ (swift V i).base) (ρ (C PowerSeries.X)) :=
  Overlap.away (parameter_regular (base_ne V i)) d (Localization.Away d)

end
end EPI.Incidence.Coble.PlaneOverlap
