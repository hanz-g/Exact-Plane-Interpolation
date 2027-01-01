import EPIPaperINodeOverlap

/-! Pass the two classifications to the overlap quotient. Edge counts now refer to failure to lift, independently of the original labels. -/
namespace EPI.Incidence.Coble.SpecialNode
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Image Bridge EPI.Leading
variable {K : Type*} [Field K] {m : ℕ} {z : Fin 2 → K} {S : Expansion K m}

open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.FastCurve
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    (V : Cover T s)

variable [CharZero K] [IsAlgClosed K]

def fastEdges : Edge T ≃ Nodes e (fast V) :=
  Quotient.congr (fastEquiv V) (fun a b => same_fast (a:=a.val) (b:=b.val))

def slowEdges : Quotient (SlowContacts.identify V.slow) ≃ Nodes e (slow V) :=
  Quotient.congr (slowEquiv V) (fun _ _ => Iff.rfl)

theorem count :
    Nat.card (Nodes e (fast V)) = 22 ∧ Nat.card (Nodes e (slow V)) = 2 := by
  rw [← Nat.card_congr (fastEdges V),← Nat.card_congr (slowEdges V)]
  exact ⟨contact_count T,SlowContacts.edge_count V.slow⟩

def fastLabel : Nodes e (fast V) ≃ Label := (fastEdges V).symm.trans (labels T)
def slowLabel : Nodes e (slow V) ≃ Bool :=
  (slowEdges V).symm.trans (SlowContacts.endpoints V.slow)

theorem fast_representative (a : Places T) :
    fastLabel V (Quotient.mk _ (fastNode V a)) = FastContacts.read a :=
  (show fastLabel V (fastEdges V (Quotient.mk _ a)) = _ from by
    rw [fastLabel,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl)

theorem slow_representative (a : SlowContacts.Points V.slow) :
    slowLabel V (Quotient.mk _ (slowNode V a)) = SlowContacts.endOf a :=
  (show slowLabel V (slowEdges V (Quotient.mk _ a)) = _ from by
    rw [slowLabel,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl)

end
end EPI.Incidence.Coble.SpecialNode
