import EPI.SeamLocalDiskCover

/-! Ordinary points on all three plane charts and directions at all ten marked points have the same simultaneous regularity. -/
namespace EPI.Incidence.Coble.LocalDisk
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

variable {S : Expansion K 11} {L₀ : Expansion K 1}
variable {g₁ f₁ : Bin (PowerSeries K)} {q₁ : Bin (Geometric K)}
variable {T : FastContacts.Family e v q}

variable {P : Fin 2 → Geometric K} {s : Bin (Geometric K)}
variable {N : SlowContacts.Atlas T s}

structure Cover (T : FastContacts.Family e v q) (s : Bin (Geometric K)) where
  slow : SlowContacts.Atlas T s
  equation : H 3 K
  velocity : Fin 2 → K
  planeRows : Levels → Bin K
  bridgeRows : Levels → Bin K
  correction : Levels → Bin K
  sextic : Equation (point e) equation
  aligned : Aligned (point e) (direction velocity (affine equation))
  seed : Seed (point e) planeRows bridgeRows
  center : Center (point e) (affine equation) velocity planeRows correction
  centers : Centers T equation velocity planeRows correction
  more : Extra e q s equation planeRows
  checks : FastRegular T

def fastPlane (C : Cover T s) : PlanePatch K → Expansion K 11
  | .front _ => C.more.affineFast
  | .back _ => T.line
  | .center _ => C.more.middleFast

def slowPlane (C : Cover T s) : PlanePatch K → Expansion K 1
  | .front _ => C.more.affineSlow
  | .back _ => C.slow.line
  | .center _ => C.more.middleSlow

def Both (S : Expansion K 11) (L₀ : Expansion K 1) (z : Fin 2 → K) :=
  L₀.base = S.base ∧ regular S z ∧ regular L₀ z

theorem Cover.ordinary [CharZero K] [IsAlgClosed K] (C : Cover T s) (b : PlanePatch K)
    (h : ¬ OnMark (point e) b.pt) : Both (fastPlane C b) (slowPlane C b) b.coord := by
  cases b with
  | front p =>
    have r := regular_of_realizes C.more.main (affine_regular e C.seed C.sextic (p:=p) h)
    exact ⟨C.more.mainSlow.base,r,slow_constant C.more.mainSlow r⟩
  | back z =>
    have r := C.checks.plane z h
    exact ⟨C.slow.line_eq.base,r,slow_constant C.slow.line_eq r⟩
  | center z =>
    have r := regular_of_realizes C.more.third (middle_regular e C.seed C.sextic (z:=z) h)
    exact ⟨C.more.thirdSlow.base,r,slow_constant C.more.thirdSlow r⟩

theorem Cover.old (C : Cover T s) (r : Fin 9) (i : Fin 2) (a : z 0 = 0) :
    Both (T.old r i) (C.slow.old r i) z :=
  ⟨(C.slow.old_eq r i).base,C.checks.old r i z a,
    slow_constant (C.slow.old_eq r i) (C.checks.old r i z a)⟩

theorem Cover.first [CharZero K] [IsAlgClosed K] (C : Cover T s) (i : Fin 2) (a : z 0 = 0) :
    Both (T.first i) (C.slow.first i) z :=
  ⟨(C.slow.first_eq i).base,C.checks.first i z a,slow_first C.slow (C.checks.first i z a)⟩

end
end EPI.Incidence.Coble.LocalDisk
