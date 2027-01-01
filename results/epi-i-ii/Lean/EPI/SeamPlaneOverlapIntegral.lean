import EPI.SeamPlaneOverlapMembers

/-! Integral homogenization and the unique parameter multiple separating each base lift from the common projective lift. -/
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

def sexticLift (V : Cover Y s) := ValuedArc.form 6 (swift V .front).base
def fastLift (V : Cover Y s) := ValuedArc.form 67 (whole (swift V .front))
def slowLift (V : Cover Y s) := ValuedArc.form 6 (whole (gentle V .front))

theorem special_lift (V : Cover Y s) :
    MvPolynomial.map PowerSeries.constantCoeff (sexticLift V) = V.equation := by
  have h := base_eq V .front
  rw [front,residualBase] at h
  rw [sexticLift,form_map,h,
    recover_form V.sextic.degree]

theorem integral_lift {q : Bin (Geometric K)}
    (a : genericOf S = q) (k : genericOf T = dehom _ i (ValuedArc.form d q)) :
    whole T = dehom _ i (ValuedArc.form d (whole S)) := by
  apply MvPolynomial.map_injective (genericMap K) (generic_inj K)
  rw [dehom_map,form_map]
  change genericOf T = dehom _ i (ValuedArc.form d (genericOf S))
  rw [a,k]

theorem integral_fast (V : Cover Y s) (a : q.totalDegree ≤ 67) (i : Patch) :
    whole (swift V i) = dehom _ i (fastLift V) :=
  integral_lift V.more.main.2.2 (generic_fast V a i)

theorem integral_slow (V : Cover Y s) (a : s.totalDegree ≤ 6) (i : Patch) :
    whole (gentle V i) = dehom _ i (slowLift V) :=
  integral_lift V.more.mainSlow.member (generic_slow V a i)

theorem error_term (V : Cover Y s) (i : Patch) :
    ∃! d, (swift V i).base = dehom _ i (sexticLift V) + d * C PowerSeries.X := by
  have h := ReesChange.extract (F₀:=(swift V i).base) (D:=1) (J:=dehom _ i (sexticLift V))
    (by rw [map_one,one_mul,dehom_map,special_lift];exact base_eq V i)
  simpa only [one_mul] using h

def correction (V : Cover Y s) (i : Patch) := (error_term V i).exists.choose

theorem integral_base (V : Cover Y s) (i : Patch) :
    (swift V i).base = dehom _ i (sexticLift V) + correction V i * C PowerSeries.X :=
  (error_term V i).exists.choose_spec

end
end EPI.Incidence.Coble.PlaneOverlap
