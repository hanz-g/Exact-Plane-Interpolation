import EPI.SeamPlaneOverlapIntegral

/-! The change of the normal generator is the coboundary of the three lift corrections, with weight six. The two section weights are 67 and 6. -/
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

def shear (V : Cover Y s) (ρ : Plane K →+* A) (i j : Patch) (t : A) :=
  turn ρ i j t (correction V j) - t^6 * ρ (correction V i)

def normal (V : Cover Y s) (ρ : Plane K →+* A) (i j : Patch) (t x y : A) :=
  t^6*x + shear V ρ i j t * y

theorem shear_base (V : Cover Y s) (p : Allowed ρ i j t) :
    turn ρ i j t (swift V j).base =
      t^6 * ρ (swift V i).base + shear V ρ i j t * ρ (C PowerSeries.X) := by
  have k : (sexticLift V).IsHomogeneous 6 := ValuedArc.form_degree ..
  rw [integral_base V j,integral_base V i,map_add,map_mul,map_add,map_mul,turn_C,
    turn_hom p k,shear]
  ring

theorem shear_fast (V : Cover Y s) (a : q.totalDegree ≤ 67) (p : Allowed ρ i j t) :
    turn ρ i j t (whole (swift V j)) = t^67 * ρ (whole (swift V i)) := by
  rw [integral_fast V a j,integral_fast V a i]
  exact turn_hom p (ValuedArc.form_degree ..)

theorem shear_slow (V : Cover Y s) (a : s.totalDegree ≤ 6) (p : Allowed ρ i j t) :
    turn ρ i j t (whole (gentle V j)) = t^6 * ρ (whole (gentle V i)) := by
  rw [integral_slow V a j,integral_slow V a i]
  exact turn_hom p (ValuedArc.form_degree ..)

theorem shear_map (V : Cover Y s) (σ : A →+* B) (ρ : Plane K →+* A)
    (i j : Patch) (t : A) :
    σ (shear V ρ i j t) = shear V (σ.comp ρ) i j (σ t) := by
  simp only [shear,map_sub,map_mul,map_pow,← turn_map,RingHom.comp_apply]

theorem normal_map (V : Cover Y s) (σ : A →+* B) (ρ : Plane K →+* A)
    (i j : Patch) (t x y : A) :
    σ (normal V ρ i j t x y) = normal V (σ.comp ρ) i j (σ t) (σ x) (σ y) := by
  rw [normal,map_add,map_mul,map_pow,map_mul,shear_map,normal]

end
end EPI.Incidence.Coble.PlaneOverlap
