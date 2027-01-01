import EPI.BridgeContacts

/-! On the twenty-two contacts the eleven equalities of normalized values cut out precisely the degree-eleven pencil. The spare interpolation value is supplied by infinity. -/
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

def oldMarks (x : Point K) : Option Label → Fin 2 → K
  | none => ![1,0]
  | some i => ![contact x i,1]

theorem old_sep (o : Marked.Open x) : Separate (oldMarks x) := by
  constructor
  · intro i
    cases i
    · exact ⟨0,one_ne_zero⟩
    exact ⟨1,one_ne_zero⟩
  intro i j h
  cases i <;> cases j <;> simp_all [oldMarks,wedge,sub_eq_zero,o.distinct.eq_iff]

def normalized (x : Point K) (P : Bin K) (i : Label) :=
  atPair (contact x i) 1 P / contact x i ^ 11

def paired (x : Point K) (P : Bin K) : Prop :=
  ∀ i : Fin 11, normalized x P (i.castAdd 11) = normalized x P (i.natAdd 11)

theorem paired_trace (l : EPI.Incidence.value Marked.system x = 0) (o : Marked.Open x)
    (t : P.IsHomogeneous 11) : paired x (trace (axis K) (conic K) P) := by
  intro i
  have r : ∀ j, normalized x (trace (axis K) (conic K) P) j =
      atPair 1 (quotient (contact x j)) P := by
    intro j
    rw [normalized,weighted_trace t _ (o.nonzero j),mul_div_cancel_left₀ _ (pow_ne_zero _ (o.nonzero j))]
  rw [r,r,← change_side l o]
  rfl

def targets (x : Point K) (P : Bin K) : Option (Fin 11) → K
  | none => atPair 1 0 P
  | some i => normalized x P (i.castAdd 11)

theorem interpolate (l : EPI.Incidence.value Marked.system x = 0) (o : Marked.Open x)
    (h : P.IsHomogeneous 22) (b : paired x P) :
    ∃ Q : Bin K, Q.IsHomogeneous 11 ∧ P = trace (axis K) (conic K) Q := by
  obtain ⟨Q,d⟩ := (extended_sep _ (parameter_inj l o)).onto
    (by decide : Fintype.card (Option (Fin 11)) ≤ 11+1) (targets x P)
  have z : ∀ i, atPair 1 (quotient (contact x i)) Q.val = normalized x P i := by
    intro i
    rcases halves i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact congrFun d (some j)
    rw [← change_side l o,← b]
    exact congrFun d (some j)
  refine ⟨Q.val,Q.property,sub_eq_zero.mp ((old_sep o).determine
    (by decide : 22+1 = Fintype.card (Option Label))
    (h.sub (trace_hom Q.property (axis_form K) (conic_form K))) ?_)⟩
  intro i
  rw [map_sub,sub_eq_zero]
  cases i with
  | none =>
    change atPair 1 0 _ = atPair 1 0 _
    rw [value_trace,axis_value,conic_value]
    simpa only [one_pow,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
      (show atPair 1 0 P = atPair 0 1 Q.val from (congrFun d none).symm)
  | some i =>
    change atPair (contact x i) 1 _ = atPair (contact x i) 1 _
    rw [weighted_trace Q.property _ (o.nonzero i),z,normalized,
      mul_div_cancel₀ _ (pow_ne_zero _ (o.nonzero i))]

end
end EPI.Incidence.Coble.Bridge
