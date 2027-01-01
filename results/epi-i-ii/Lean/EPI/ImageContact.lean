import EPI.ImagePencil

/-! Index the contacts twice, first as twenty branches and four anchors and then as twelve unramified pairs, including 0 and infinity. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] {x : Point K}

abbrev Contact := Bool ⊕ Marked.Label
abbrev Spot := Option (Fin 11) × Bool

def parameter (x : Point K) : Contact → Fin 2 → K
  | .inl b => branch x (none,b)
  | .inr i => ![Marked.contact x i,1]

def slot : Spot → Contact
  | (none,b) => .inl b
  | (some i,false) => .inr (i.castAdd 11)
  | (some i,true) => .inr (i.natAdd 11)

def original : Branch ⊕ Fin 4 → Contact
  | .inl (none,b) => .inl b
  | .inl (some i,b) => .inr (label (i,b))
  | .inr i => .inr (i.castAdd 18)

theorem slot_bijective : Function.Bijective slot := by
  have h : ∀ a b, slot a = slot b → a = b := by decide +kernel
  exact (Fintype.bijective_iff_injective_and_card slot).mpr
    ⟨fun _ _ => h _ _,by decide⟩

theorem original_bijective : Function.Bijective original := by
  have h : ∀ a b, original a = original b → a = b := by decide +kernel
  exact (Fintype.bijective_iff_injective_and_card original).mpr
    ⟨fun _ _ => h _ _,by decide⟩

theorem original_branch (x : Point K) (i : Branch) :
    parameter x (original (.inl i)) = branch x i := by
  rcases i with ⟨_|i,b⟩ <;> rfl

theorem original_residual (x : Point K) (i : Fin 4) :
    parameter x (original (.inr i)) = ![Marked.root x i,1] := rfl

theorem parameter_sep (o : Marked.Open x) : Separate (parameter x) := by
  constructor
  · rintro (b|i)
    · exact branch_ne x (none,b)
    exact ⟨1,one_ne_zero⟩
  rintro (b|i) (c|j) l
  · exact (branch_sep o).distinct (none,b) (none,c) (by simp_all)
  · cases b <;> simp [wedge,parameter,branch,o.nonzero]
  · cases c <;> simp [wedge,parameter,branch,o.nonzero]
  simp only [Sum.inr.injEq,ne_eq] at l
  simpa [parameter,wedge,sub_ne_zero] using o.distinct.ne l

def spot (x : Point K) (a : Spot) := parameter x (slot a)

theorem spot_sep (o : Marked.Open x) : Separate (spot x) :=
  ⟨fun i => (parameter_sep o).ne (slot i),fun _ _ l =>
    (parameter_sep o).distinct _ _ (slot_bijective.1.ne l)⟩

end
end EPI.Incidence.Image
