import EPIPaperINodeEnds

/-! The graph of intrinsic blocked points, counted on the chart overlap quotient. -/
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

def fastJoins (p : Nodes e (fast V)) := joins (fastLabel V p)

theorem fast_loops :
    ∃ l : Fin 16 → Nodes e (fast V), ∃ s : Fin 6 → Nodes e (fast V),
      Function.Bijective (Sum.elim l s) ∧
      (∀ i, fastJoins V (l i) (longVertices i) (longVertices (i+1))) ∧
      (∀ i, fastJoins V (s i) (shortVertices i) (shortVertices (i+1))) ∧
      Function.Injective longVertices ∧ Function.Injective shortVertices ∧
      (∀ i j, longVertices i = shortVertices j ↔ i = 0 ∧ j = 0) ∧
      longVertices 0 = lineV ∧ shortVertices 0 = lineV ∧
      (∀ x, (∃ i, longVertices i = x) ∨ ∃ i, shortVertices i = x) := by
  let L := (fastLabel V).symm
  refine ⟨L ∘ longWalk,L ∘ shortWalk,?_,?_,?_,vertices_simple.1,vertices_simple.2.1,
    vertices_simple.2.2,rfl,rfl,all_vertices⟩
  · have h : Sum.elim (L ∘ longWalk) (L ∘ shortWalk) = L ∘ visits :=
      funext fun i => by cases i <;> rfl
    rw [h]
    exact L.bijective.comp walks.2.2.1
  · intro i
    simpa only [fastJoins,Function.comp_apply,L,Equiv.apply_symm_apply] using consecutive.1 i
  · intro i
    simpa only [fastJoins,Function.comp_apply,L,Equiv.apply_symm_apply] using consecutive.2 i

def slowJoins (_ : Nodes e (slow V)) (x y : Bool) : Prop :=
  (x = false ∧ y = true) ∨ (y = false ∧ x = true)

def oval (i : Fin 2) : Bool := decide (i = 1)

theorem slow_loop :
    ∃ l : Fin 2 → Nodes e (slow V), Function.Bijective l ∧
      (∀ i, slowJoins V (l i) (oval i) (oval (i+1))) ∧
      Function.Bijective oval ∧ (∀ i, slowLabel V (l i) = oval i) := by
  have h : Function.Bijective oval := by
    unfold Function.Bijective Function.Injective Function.Surjective
    decide +kernel
  refine ⟨(slowLabel V).symm ∘ oval,(slowLabel V).symm.bijective.comp h,
    ?_,h,fun _ => Equiv.apply_symm_apply _ _⟩
  intro i
  fin_cases i
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩

end
end EPI.Incidence.Coble.SpecialNode
