import EPI.SeamOverlapActual

/-! All three standard planes with uniform homogeneous coordinates over every coefficient ring. -/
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

inductive Patch where
  | front
  | middle
  | last

def axis : Patch → Fin 3
  | .front => 0
  | .middle => 1
  | .last => 2

def free : Patch → Fin 2 → Fin 3
  | .front => ![1,2]
  | .middle => ![0,2]
  | .last => ![0,1]

def vector (x : Fin 2 → A) : Patch → Fin 3 → A
  | .front => ![1,x 0,x 1]
  | .middle => ![x 0,1,x 1]
  | .last => ![x 0,x 1,1]

def coordinate (i : Patch) (j : Fin 3) : Bin A := vector X i j
def dehom (A : Type*) [CommRing A] (i : Patch) :
    MvPolynomial (Fin 3) A →+* Bin A := eval₂Hom C (coordinate i)

theorem coord_axis (i : Patch) : coordinate i (axis i) = (1 : Bin A) := by
  cases i <;> rfl

theorem coord_free (i : Patch) (r : Fin 2) : coordinate i (free i r) = (X r : Bin A) := by
  cases i <;> fin_cases r <;> rfl

theorem exhaustive (i : Patch) (j : Fin 3) : j = axis i ∨ ∃ r, j = free i r := by
  cases i <;> fin_cases j <;> decide

theorem coord_map (σ : A →+* B) (i : Patch) (j : Fin 3) :
    MvPolynomial.map σ (coordinate i j) = coordinate i j := by
  rcases exhaustive i j with rfl|⟨k,rfl⟩
  · rw [coord_axis,coord_axis,map_one]
  rw [coord_free,coord_free,map_X]

theorem dehom_C (i : Patch) (a : A) : dehom A i (C a) = C a := eval₂Hom_C ..
theorem dehom_X (i : Patch) (j : Fin 3) : dehom A i (X j) = coordinate i j := eval₂Hom_X' ..

theorem dehom_map (σ : A →+* B) (i : Patch) (F : MvPolynomial (Fin 3) A) :
    MvPolynomial.map σ (dehom A i F) = dehom B i (MvPolynomial.map σ F) := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [dehom_C,map_C,map_C,dehom_C]
  | add F G r s => rw [map_add,map_add,r,s,map_add,map_add]
  | mul_X F j r => rw [map_mul,map_mul,r,map_mul,map_X,map_mul,dehom_X,dehom_X,coord_map]

end
end EPI.Incidence.Coble.PlaneOverlap
