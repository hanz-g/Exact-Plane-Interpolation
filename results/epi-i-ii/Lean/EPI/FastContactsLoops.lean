import EPI.FastContactsCycles

/-! The two cycles use each equivalence class of actual contacts once. Their ends agree with the local equations for every representative. -/
namespace EPI.Incidence.Coble.FastContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

open FastCurve
variable {b₀ b₁ : Bool} {Y : Fin 2 → Bin K}

variable {q₀ : Bin K} {r₀ s₀ : K} {k₀ k₁ : K} {j₀ j₁ : Fin 11}

variable {M : Frame K} {ν : Fin 2 → K}

variable {α β γ : Label} {S : Expansion K 11}

variable {T : Family e v q} {P Q : Location K}
variable {i' : Fin 2}

variable [CharZero K]

abbrev Edge (T : Family e v q) := Quotient (overlaps T)

def attachedTo (T : Family e v q) (u : Edge T) := joins (labels T u)

theorem edge_data (T : Family e v q) (P : Places T) :
    let α := labels T (Quotient.mk _ P)
    oldEnd α = component P.val ∧
    AtContact PowerSeries.constantCoeff P.val.xy (chart T P.val).base (chart T P.val).layer ∧
    ∃ M, Ruling (point e) (parameterAt (point e) α)
      (fiberAt P.val.xy (specialLayers (chart T P.val))) M ∧
      ∀ j, Hit (point e) M 1 0 j ↔ bridgeEnd α = j :=
  ⟨(read_spec P).component_eq,(edge_coordinates P).1,(read_spec P).frame_eq T⟩

theorem loops (T : Family e v q) :
    ∃ l : Fin 16 → Edge T, ∃ s : Fin 6 → Edge T,
      Function.Bijective (Sum.elim l s) ∧
      (∀ i, attachedTo T (l i) (longVertices i) (longVertices (i+1))) ∧
      (∀ i, attachedTo T (s i) (shortVertices i) (shortVertices (i+1))) ∧
      Function.Injective longVertices ∧ Function.Injective shortVertices ∧
      (∀ i j, longVertices i = shortVertices j ↔ i = 0 ∧ j = 0) ∧
      longVertices 0 = lineV ∧ shortVertices 0 = lineV ∧
      (∀ x, (∃ i, longVertices i = x) ∨ ∃ i, shortVertices i = x) := by
  let L := (labels T).symm
  refine ⟨L ∘ longWalk,L ∘ shortWalk,?_,?_,?_,vertices_simple.1,vertices_simple.2.1,
    vertices_simple.2.2,rfl,rfl,all_vertices⟩
  · have h : Sum.elim (L ∘ longWalk) (L ∘ shortWalk) = L ∘ visits :=
      funext fun i => by cases i <;> rfl
    rw [h]
    exact L.bijective.comp walks.2.2.1
  · intro i
    simpa only [attachedTo,Function.comp_apply,L,Equiv.apply_symm_apply] using consecutive.1 i
  · intro i
    simpa only [attachedTo,Function.comp_apply,L,Equiv.apply_symm_apply] using consecutive.2 i

end
end EPI.Incidence.Coble.FastContacts
