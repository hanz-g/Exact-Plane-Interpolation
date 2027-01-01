import Lean

/-! Only ordinary typed function application and equality transport.
Both domain and codomain identifications are explicit consequences of
the checked section equalities. No arbitrary HEq application principle. -/
set_option autoImplicit false
namespace EPISharedActualRowNativeEvalHEqTransport
universe u

theorem heq_eval_of_checked_domain_codomain
    (A A' B B' : Sort u) (f : A → B) (g : A' → B')
    (s : A) (t : A') (hf : HEq f g) (hs : HEq s t)
    (hB : B = B') : HEq (f s) (g t) := by
  have hA : A=A' := type_eq_of_heq hs
  cases hA
  cases hB
  have hf' : f=g := eq_of_heq hf
  have hs' : s=t := eq_of_heq hs
  subst g
  subst t
  exact HEq.refl (f s)

theorem exact_named_frame_eval_from_checked_operands
    (A A' B B' : Sort u) (f : A → B) (g : A' → B')
    (s : A) (t : A') (r : B) (r' : B')
    (hf : HEq f g) (hs : HEq s t) (hr : HEq r r')
    (h : f s=r) : g t=r' := by
  have hA : A=A' := type_eq_of_heq hs
  have hB : B=B' := type_eq_of_heq hr
  cases hA
  cases hB
  have hf' : f=g := eq_of_heq hf
  have hs' : s=t := eq_of_heq hs
  have hr' : r=r' := eq_of_heq hr
  subst g
  subst t
  subst r'
  exact h

end EPISharedActualRowNativeEvalHEqTransport
