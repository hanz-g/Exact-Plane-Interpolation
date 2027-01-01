import EPI.SeamLabelMatches

/-! Every actual plane, radial and opposite-chart overlap and every composite transports labels. -/
namespace EPI.Incidence.Coble.LabelFrame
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
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.Moments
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

variable {M N : Frame K} {ν : Fin 2 → K}

variable [CharZero K]
variable {ρ₁ ρ₂ ρ₃ : Plane K →+* K} {a₁ b₁ a₂ b₂ : K}
variable {D₂ : Expansion K 11} {E₂ : Expansion K 1}
variable {j₁ j₂ : Fin 11}

omit [CharZero K] in
theorem Matches.trans (p : Matches D E ρ₁ D' E' ρ₂ a₁ b₁)
    (q : Matches D' E' ρ₂ D₂ E₂ ρ₃ a₂ b₂) :
    Matches D E ρ₁ D₂ E₂ ρ₃ (a₂*a₁) (a₂*b₁+b₂) := by
  refine ⟨mul_ne_zero q.unit p.unit,fun u v => ?_⟩
  rw [show a₂*a₁*u + (a₂*b₁+b₂)*v = a₂*(a₁*u+b₁*v)+b₂*v by ring]
  have g := q.roots (a₁*u+b₁*v) v
  exact ⟨g.1.trans (p.roots u v).1,g.2.trans (p.roots u v).2⟩

omit [CharZero K] in
theorem plane (h : Front V i j) (p : Allowed ρ₁ i j a₁) :
    Matches (swift V i) (gentle V i) ρ₁ (swift V j) (gentle V j) (turn ρ₁ i j a₁)
      (a₁^6) (shear V ρ₁ i j a₁) :=
  ⟨pow_ne_zero _ (left_ne_zero_of_mul_eq_one p),h.test p⟩

omit [CharZero K] in
theorem on_ray {w : Fin 2 → PowerSeries K} (r : RadialPair D' D E' E w i₀ n m g)
    (p : IsUnit (ρ₁ (X 0))) :
    Matches D E ρ₁ D' E' (ρ₁.comp (radial w i₀)) (ρ₁ (X 0)^2) (ρ₁ g) :=
  ⟨pow_ne_zero _ p.ne_zero,r.overlap p⟩

omit [CharZero K] in
theorem opposite {c : Inverted K} (r : Paired D D' E E' n m c)
    (p : ρ₁ (X 1)*a₁ = 1) (q : IsUnit (ρ₁ (X 1))) :
    Matches D E ρ₁ D' E' (angular ρ₁ a₁) (a₁^2) (extend q c) :=
  ⟨pow_ne_zero _ (right_ne_zero_of_mul_eq_one p),r.test p q⟩
end
end EPI.Incidence.Coble.LabelFrame
