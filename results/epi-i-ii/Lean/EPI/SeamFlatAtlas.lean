import EPI.SeamFlatPlane

/-! Twenty-three opens serve all unmarked plane points and every direction above each of the ten marks for the two actual divisors. -/
namespace EPI.Incidence.Coble.SeamFlat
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
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open Polynomial
variable {P Q D : Polynomial A} {J : A}

variable {S : Expansion K m} {z : Fin 2 → K}

variable {d₀ : Bin K} {i : Face}

open Image
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {P₀ : Fin 2 → Geometric K} {y₀ : Input → PowerSeries K}
variable {W₀ : Ten → Fin 2 → PowerSeries K}
variable [CharZero K] [IsAlgClosed K]

structure Opens (K : Type*) [Field K] where
  plane : Patch → Bin K
  first : Fin 2 → Bin K
  old : Fin 9 → Fin 2 → Bin K

structure Atlas (V : Cover Y s) (U : Opens K) : Prop where
  plane : ∀ j, Together (swift V j) (gentle V j) (U.plane j)
  first : ∀ i, Together (Y.first i) (V.slow.first i) (U.first i)
  old : ∀ r i, Together (Y.old r i) (V.slow.old r i) (U.old r i)

theorem atlas (V : Cover Y s) : ∃ U, Atlas V U := by
  choose z a using off_sample e
  choose d b using fun j => together (regular_at V j (a j))
  choose f w using fun i => together (V.first i (z:=0) rfl)
  choose g t using fun r i => together (V.old r i (z:=0) rfl)
  exact ⟨⟨d,f,g⟩,b,w,t⟩

variable {U : Opens K}

theorem Atlas.plane_unit (l : Atlas V U) (j : Patch)
    (k : ¬ OnMark (point e) (vector z j)) : MvPolynomial.eval z (U.plane j) ≠ 0 :=
  (l.plane j).covers z (regular_at V j k)

theorem Atlas.first_unit (l : Atlas V U) (i : Fin 2)
    (k : z 0 = 0) : MvPolynomial.eval z (U.first i) ≠ 0 :=
  (l.first i).covers z (V.first i k)

omit [CharZero K] [IsAlgClosed K] in
theorem Atlas.old_unit (l : Atlas V U) (r : Fin 9) (i : Fin 2)
    (k : z 0 = 0) : MvPolynomial.eval z (U.old r i) ≠ 0 :=
  (l.old r i).covers z (V.old r i k)
end
end EPI.Incidence.Coble.SeamFlat
