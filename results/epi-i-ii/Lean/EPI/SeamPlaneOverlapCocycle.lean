import EPI.SeamPlaneOverlapShear

/-! The normal coordinate has an exact cocycle on the three plane charts, including over nonreduced rings. -/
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

theorem shear_comp (V : Cover Y s) (p : Allowed ρ i j t) (k : A) (l : Patch) :
    shear V ρ i l (k*t) = k^6 * shear V ρ i j t + shear V (turn ρ i j t) j l k := by
  rw [shear,shear,shear,turn_comp p,mul_pow]
  ring

theorem normal_comp (V : Cover Y s) (p : Allowed ρ i j t) (k x y : A) (l : Patch) :
    normal V (turn ρ i j t) j l k (normal V ρ i j t x y) y = normal V ρ i l (k*t) x y := by
  simp only [normal,shear_comp V p k l,mul_pow]
  ring

theorem normal_self (V : Cover Y s) (ρ : Plane K →+* A) (i : Patch) (x y : A) :
    normal V ρ i i 1 x y = x := by
  simp only [normal,shear,turn_self,one_pow,one_mul,sub_self,zero_mul,add_zero]

theorem normal_inverse (V : Cover Y s) (p : Allowed ρ i j t) (x y : A) :
    normal V (turn ρ i j t) j i (ρ (denom i j)) (normal V ρ i j t x y) y = x := by
  rw [normal_comp V p,mul_comm,show t*ρ (denom i j) = 1 from p,normal_self]

theorem ray_scale (V : Cover Y s) (ρ : Plane K →+* A) (i j : Patch) (t x y a : A) :
    normal V ρ i j t (a*x) (a*y) = a * normal V ρ i j t x y := by
  unfold normal
  ring

end
end EPI.Incidence.Coble.PlaneOverlap
