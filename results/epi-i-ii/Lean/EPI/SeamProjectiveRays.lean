import EPI.SeamProjectivePlane

/-! The radial and reciprocal slope chart changes transport the full frame up to one unit. -/
namespace EPI.Incidence.Coble.ProjectiveRows
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

open MvPolynomial

variable {D' : Expansion K 11} {E' : Expansion K 1} {m n : ℕ} {H : Expansion K m}
variable {ρ ξ : Bin K →+* A} {x' y' : K} {α β u t a b k : A}

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal
variable {i j : Patch} {w : Fin 2 → PowerSeries K} {i₀ : Fin 2} {γ : Plane K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable [CharZero K]

theorem rays (g : RadialPair D' D E' E w i₀ m n γ)
    (p : IsUnit (closed ρ (X 0))) (h : Active e D E x y ρ)
    (r : Active e D' E' x' y' (restrictBase ((closed ρ).comp (radial w i₀)))) :
    Change e D E x y ρ D' E' x' y' (restrictBase ((closed ρ).comp (radial w i₀)))
      (closed ρ (X 0)^2) (closed ρ γ) := by
  have a := closed_restrict (φ:=(closed ρ).comp (radial w i₀))
    (by rw [RingHom.comp_apply,radial_C,closed_param])
  refine change h r (fun b => ?_) (p.pow 2) ?_
  · rw [a,RingHom.comp_apply,radial_C]
  rw [a]
  exact g.overlap p

theorem angles {c : Inverted K} (g : Paired D D' E E' m n c)
    (l : closed ρ (X 1)*k = 1) (p : IsUnit (closed ρ (X 1))) (h : Active e D E x y ρ)
    (r : Active e D' E' x' y' (restrictBase (angular (closed ρ) k))) :
    Change e D E x y ρ D' E' x' y' (restrictBase (angular (closed ρ) k))
      (k^2) (extend p c) := by
  have a := closed_restrict (φ:=angular (closed ρ) k)
    (by rw [angular_C,closed_param])
  refine change h r (fun b => ?_) ((IsUnit.of_mul_eq_one_right _ l).pow 2) ?_
  · rw [a,angular_C]
  rw [a]
  exact g.test l p
end
end EPI.Incidence.Coble.ProjectiveRows
