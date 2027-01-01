import EPI.SeamPlaneOverlapCoordinates

/-! Change projective charts by normalizing the next coordinate to one. This works over every test ring. -/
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

def denom (i j : Patch) : Bin A := coordinate i (axis j)

def turn (ρ : Plane K →+* A) (i j : Patch) (t : A) : Plane K →+* A :=
  eval₂Hom (ρ.comp C) (fun k => t * ρ (coordinate i (free j k)))

def Allowed (ρ : Plane K →+* A) (i j : Patch) (t : A) :=
  t * ρ (denom i j) = 1

theorem turn_C (ρ : Plane K →+* A) (i j : Patch) (t : A) (a : PowerSeries K) :
    turn ρ i j t (C a) = ρ (C a) := eval₂Hom_C ..

theorem turn_X (ρ : Plane K →+* A) (i j : Patch) (t : A) (k : Fin 2) :
    turn ρ i j t (X k) = t * ρ (coordinate i (free j k)) := eval₂Hom_X' ..

theorem turn_coordinate (p : Allowed ρ i j t) (k : Fin 3) :
    turn ρ i j t (coordinate j k) = t * ρ (coordinate i k) := by
  rcases exhaustive j k with rfl|⟨a,rfl⟩
  · rw [coord_axis,map_one]
    exact p.symm
  rw [coord_free,turn_X]

theorem turn_map (ρ : Plane K →+* A) (σ : A →+* B) (i j : Patch) (t : A) :
    σ.comp (turn ρ i j t) = turn (σ.comp ρ) i j (σ t) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply,turn_C]
  intro r
  simp only [RingHom.comp_apply,turn_X,map_mul]

theorem scalar_eval (ρ : Plane K →+* A) (i : Patch) (F : MvPolynomial (Fin 3) (PowerSeries K)) :
    ρ (dehom _ i F) = eval (ρ ∘ coordinate i) (MvPolynomial.map (ρ.comp C) F) := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [dehom_C,map_C,eval_C,RingHom.comp_apply]
  | add F G r s => rw [map_add,map_add,r,s,map_add,map_add]
  | mul_X F j r => rw [map_mul,map_mul,r,map_mul,map_X,map_mul,dehom_X,eval_X];rfl

theorem turn_hom {F : MvPolynomial (Fin 3) (PowerSeries K)}
    (p : Allowed ρ i j t) (h : F.IsHomogeneous d) :
    turn ρ i j t (dehom _ j F) = t^d * ρ (dehom _ i F) := by
  have c : (turn ρ i j t).comp C = ρ.comp C := RingHom.ext (turn_C ρ i j t)
  have b : turn ρ i j t ∘ coordinate j = t • (ρ ∘ coordinate i) := funext (turn_coordinate p)
  rw [scalar_eval,scalar_eval ρ,c,b,(h.map _).eval_smul]

end
end EPI.Incidence.Coble.PlaneOverlap
