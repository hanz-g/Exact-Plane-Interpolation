import EPI.SlowContactsLayer

/-! All slow chart equations using exactly the sextic lifts in the fast family. The initial layer is a unit off the moving exceptional curve and its radial equation there. -/
namespace EPI.Incidence.Coble.SlowContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.FastContacts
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

open FastCurve
variable {s : Bin (Geometric K)}

def lineCurve (s : Bin (Geometric K)) :=
  lastPlane (Geometric K) (ValuedArc.form 6 s)

def oldCurve (v : Ten → Geometric K × Geometric K) (s : Bin (Geometric K)) (r : Fin 9) (i : Fin 2) :=
  strict (v (indexOf r)) i 2 s

def firstCurve (v : Ten → Geometric K × Geometric K) (s : Bin (Geometric K)) (i : Fin 2) :=
  strict (v 0) i 1 s

theorem plane_slow (l : Equation (point e) F) (k : Centers T F u W G₀)
    (h : Linked (standard K) (affine F) s) :
    ∃ L₀, Matches T.line 1 (lineCurve s) L₀ := by
  apply along
  rw [one_mul,k.plane_base,lineCurve]
  have y := h.forms 6
  rw [recover_form l.degree] at y
  exact last_link y

theorem old_slow (k : Centers T F u W G₀)
    (b : MarkedPair (standard K) (site (point e)) v)
    (h : Linked (standard K) (affine F) s) (r : Fin 9) (i : Fin 2) :
    ∃ L₀, Matches (T.old r i) 1 (oldCurve v s r i) L₀ := by
  apply along
  rw [one_mul,k.old_base]
  exact strict_link (mark_coord b _) h _ _

theorem first_slow [CharZero K] [IsAlgClosed K]
    (l : Equation (point e) F) (k : Centers T F u W G₀)
    (b : MarkedPair (standard K) (site (point e)) v)
    (h : Linked (standard K) (affine F) s) (i : Fin 2) :
    ∃ L₀, Matches (T.first i) (X 0) (firstCurve v s i) L₀ := by
  apply along
  have d := mark_coord b 0
  rw [first_site] at d
  rw [k.first_base,← MarkedMeet.strict_lower (m:=1) i (Seam.node e l).order.1]
  exact strict_link d h 1 i

end
end EPI.Incidence.Coble.SlowContacts
