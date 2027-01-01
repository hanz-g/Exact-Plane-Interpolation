import EPI.BridgeLine

/-! Simultaneous matching on the two arms in Part I, Proposition 2.1. For the fast pencil the old line is forced. Both nonzero choices admit unique weighted bridge polynomials. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}

variable {s q P : Bin K} {F G : Bin (Bin K)}
variable {x : Point K} {e : FieldOfDefinition →+* K} {a b : K}

variable {l : EPI.Incidence.value Marked.system x = 0} {o : Marked.Open x}

open Module

variable {i : Label}

variable [CharZero K]

def matched (P : Bin K) (m : ℕ) (F : Bin (Bin K)) : Prop :=
  bidegree m F ∧ weighted (axis K) (conic K) m F ∧ atPair 1 0 F = P

theorem matched.generated (t : matched P m F) :
    generated (axis K) (conic K) m F := (frame_criterion t.1).mp t.2.1

theorem matched.single (t : matched P m F) (u : matched P m G) : F = G :=
  unique t.generated u.generated (t.2.2.trans u.2.2.symm)

theorem match_of_trace {Q : Bin K} (l : Q.IsHomogeneous m)
    (h : P = trace (axis K) (conic K) Q) : ∃! F, matched P m F := by
  have a : generated (axis K) (conic K) m
      (change (axis K) (conic K) (MvPolynomial.map C Q)) := ⟨_,l,rfl⟩
  have y : matched P m _ :=
    ⟨specified l (axis_form K) (conic_form K),a.weighted,(trace_formula _ _ _).trans h.symm⟩
  exact ⟨_,y,fun _ k => k.single y⟩

theorem matching (o : Marked.Open x) (l : EPI.Incidence.value Marked.system x = 0)
    (h : P.IsHomogeneous 22) : (∃! F, matched P 11 F) ↔ paired x P := by
  constructor
  · rintro ⟨F,t,_⟩
    obtain ⟨Q,a,c⟩ := t.generated.trace
    rw [← t.2.2,c]
    exact paired_trace l o a
  intro r
  obtain ⟨_,d,k⟩ := interpolate l o h r
  exact match_of_trace d k

theorem fast_match (e : FieldOfDefinition →+* K) (a b : K) :
    (∃! F, matched (old (point e) a b) 11 F) ↔ b = 0 :=
  (matching (opens e) (point_solves e) (old_hom _ a b)).trans
    (old_paired (opens e) (point_solves e) _ _)

theorem fast_section (e : FieldOfDefinition →+* K) :
    ∃! F, matched (old (point e) 1 0) 11 F ∧ F ≠ 0 := by
  obtain ⟨F,k,j⟩ := (fast_match e 1 0).mpr rfl
  exact ⟨F,⟨k,fun r => old_ne (opens e) (k.2.2.symm.trans (by rw [r,map_zero]))⟩,
    fun _ a => j _ a.1⟩

theorem slow_section (K : Type*) [Field K] [CharZero K] :
    ∃! F, matched (axis K) 1 F := by
  apply match_of_trace (isHomogeneous_X K (0:Fin 2))
  simp [trace]

end
end EPI.Incidence.Coble.Bridge
