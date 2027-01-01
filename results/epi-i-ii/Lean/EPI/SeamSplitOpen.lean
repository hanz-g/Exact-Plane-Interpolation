import EPI.SeamSplitClosed

/-! The two distinguished opens and both exact equations over the actual principal center rings and all base changes. -/
namespace EPI.Incidence.Coble.SplitSections
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A : Type*} [Field K] [CommRing A]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

variable {D' : Expansion K 11} {E' : Expansion K 1} {z' ν' : Fin 2 → K} {x' y' a b : K}

variable {N : Frame K} {j : Fin 11}

open MvPolynomial

open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ValuedArc Image FastCurve
variable {w : Fin 2 → PowerSeries K} {p : K × K} {i : Fin 2} {m n : ℕ} {g : Plane K}

open SeamAffine
variable {bad : (Fin 2 → K) → Prop} {F G : Bin K}

variable {t : Bin K} {ρ : Bin K →+* A}

variable [CharZero K] [IsAlgClosed K]

theorem Basis.cover (q : Basis e D E bad) (h : Avoids bad t) :
    Ideal.span {baseDet e D E (basicMap D t) 1 0,baseDet e D E (basicMap D t) 0 1} = ⊤ :=
  (q.center h).opens

theorem Basis.localize (q : Basis e D E bad) (h : Avoids bad t) (x y : K) :
    IsSplit e D E x y
      ((algebraMap (Basic D t) (Localization.Away (baseDet e D E (basicMap D t) x y))).comp
        (basicMap D t)) := by
  have := q.reduced
  exact (q.center h).away x y

theorem Basis.base_change (q : Basis e D E bad) (h : Avoids bad t)
    (σ : Basic D t →+* A) (d : IsUnit (σ (baseDet e D E (basicMap D t) x y))) :
    IsSplit e D E x y (σ.comp (basicMap D t)) := by
  have := q.reduced
  exact (q.center h).lift σ d
end
end EPI.Incidence.Coble.SplitSections
