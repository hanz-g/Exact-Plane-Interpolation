import EPIPaperINodeSlow

/-! Identify ordinary representatives by their projective point and exceptional representatives by the marked centre and tangent ray. -/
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

def SamePoint : Window K → Window K → Prop
  | .plane b, .plane c => Parallel b.pt c.pt
  | .old r i z, .old s j w =>
      r = s ∧ Parallel (PlaneBlowup.ray i (z 1)) (PlaneBlowup.ray j (w 1))
  | .first i z, .first j w => Parallel (PlaneBlowup.ray i (z 1)) (PlaneBlowup.ray j (w 1))
  | _, _ => False

theorem refl_line {n : ℕ} (v : Fin n → K) : Parallel v v := fun _ _ => mul_comm _ _

theorem same_point_equiv : Equivalence (SamePoint (K:=K)) := by
  constructor
  · intro a
    cases a with
    | plane _ | first _ _ => exact refl_line _
    | old _ _ _ => exact ⟨rfl,refl_line _⟩
  · intro a b
    cases a <;> cases b <;> simp only [SamePoint] <;> intro p <;> try contradiction
    · exact p.symm
    · exact ⟨p.1.symm,p.2.symm⟩
    exact p.symm
  intro a b c
  cases a <;> cases b <;> cases c <;> simp only [SamePoint] <;> intro p q <;> try contradiction
  · exact p.trans (plane_nonzero _) q
  · exact ⟨p.1.trans q.1,p.2.trans (ray_ne _ _) q.2⟩
  exact p.trans (ray_ne _ _) q

def glue (e : FieldOfDefinition →+* K) (A : Window K → Expansion K m) :
    Setoid (Singular e A) :=
  Setoid.comap Subtype.val ⟨SamePoint,same_point_equiv⟩

abbrev Nodes (e : FieldOfDefinition →+* K) (A : Window K → Expansion K m) :=
  Quotient (glue e A)

theorem present_same {a b : Fin 2 → K} :
    Parallel (present a) (present b) ↔ a = b := by
  refine ⟨fun h => ?_,fun e => e ▸ refl_line _⟩
  funext i
  fin_cases i
  · simpa [present] using h 0 2
  simpa [present] using h 1 2

theorem same_fast {a b : Location K} :
    Same a b ↔ SamePoint (fromFast a) (fromFast b) := by
  cases a <;> cases b <;> simp only [Same,SamePoint,fromFast,PlanePatch.pt,present_same]

end
end EPI.Incidence.Coble.SpecialNode
