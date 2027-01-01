import EPI.ImageDimension

/-! Twenty distinct branch parameters and their projective proportionality factors, including both normalized endpoints. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] {x : Point K}

abbrev Node := Option (Fin 9)
abbrev Branch := Node × Bool

def label (i : Fin 9 × Bool) := if i.2 then (Marked.node i.1).2 else (Marked.node i.1).1

theorem label_inj : Function.Injective label := by
  change ∀ ⦃i j⦄, label i = label j → i = j
  decide +kernel

def branch (x : Point K) : Branch → Fin 2 → K
  | (none,false) => ![0,1]
  | (none,true) => ![1,0]
  | (some i,a) => ![Marked.contact x (label (i,a)),1]

theorem branch_ne (x : Point K) (i : Branch) : ∃ j, branch x i j ≠ 0 := by
  rcases i with ⟨_|i,a⟩
  · cases a
    · exact ⟨1,one_ne_zero⟩
    exact ⟨0,one_ne_zero⟩
  exact ⟨1,one_ne_zero⟩

theorem branch_sep (o : Marked.Open x) : Separate (branch x) := by
  refine ⟨branch_ne x,?_⟩
  rintro ⟨_|i,a⟩ ⟨_|j,b⟩ h
  · cases a <;> cases b <;> simp_all [branch,wedge]
  · cases a <;> simp [wedge,branch,o.nonzero]
  · cases b <;> simp [wedge,branch,o.nonzero]
  have n : (i,a) ≠ (j,b) := by
    intro e
    cases e
    exact h rfl
  simpa [branch,wedge,sub_ne_zero] using o.distinct.ne (label_inj.ne n)

def ratio (x : Point K) : Node → K
  | none => x 0
  | some i => Term.atPoint x (Marked.Y (Marked.left i)) /
      Term.atPoint x (Marked.Y (Marked.right i))

theorem ratio_ne (o : Marked.Open x) (i : Node) : ratio x i ≠ 0 := by
  cases i with
  | none => exact o.base
  | some i => exact div_ne_zero (o.chart i).1 (o.chart i).2

def atPair (x : Point K) (a : Fin 2 → K) := Marked.triple x (a 0) (a 1)

theorem paired (o : Marked.Open x) (s : value Marked.system x = 0) (i : Node) :
    atPair x (branch x (i,false)) = ratio x i • atPair x (branch x (i,true)) := by
  cases i with
  | none =>
    change Marked.triple x 0 1 = x 0 • Marked.triple x 1 0
    rw [(Marked.endpoints x).1,(Marked.endpoints x).2]
    funext j
    fin_cases j <;> simp
  | some i =>
    have z := (Marked.same_node o s i).2.2
    let a := Term.atPoint x (Marked.Y (Marked.left i))
    let b := Term.atPoint x (Marked.Y (Marked.right i))
    have e : b • atPair x (branch x (some i,false)) =
        a • atPair x (branch x (some i,true)) := by
      have f (c : Marked.E) : Marked.onLine x (Term.atPoint x c) 1 =
          Term.atPoint x (Marked.Y c) := congrFun (Marked.evaluate x c) 1
      rw [f,f] at z
      exact z
    have u := congrArg (fun t : Fin 3 → K => b⁻¹ • t) e
    rw [inv_smul_smul₀ (show b ≠ 0 from (o.chart i).2),smul_smul,mul_comm,
      ← div_eq_mul_inv] at u
    exact u

end
end EPI.Incidence.Image
