import EPI.VaryFractions

/-! Regularity orders descend, and translated Taylor coefficients specialize by functoriality on the ring of related pairs. -/
namespace EPI.Incidence.Coble.Deform
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge BiranII EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L S : Type*} [Field K] [Field L] [CommRing S] {π : Place S K L}
variable {x : Point K} {x' : Point L} {e : FieldOfDefinition →+* K}
variable {f p q j : R K} {f' p' q' j' : R L} {m n d : ℕ}

variable {a b : Rat K} {a' b' : Rat L}


theorem variable_rel (π : Place S K L) (i : Fin 2) : Coeff π (X i) (X i) :=
  Coeff.monomial' π _ (.one π)

theorem axis_rel (π : Place S K L) : Coeff π (axis K) (axis L) :=
  (polynomialLink π).mul (variable_rel _ 0) (variable_rel _ 1)

theorem RatRel.along (l : RatRel π a a') (t : Along m a') : Along m a := by
  obtain ⟨p,q,P,Q,w,_,h,r,s⟩ := l
  have d := (Along.regular Q).mul t
  rw [zero_add,s,along_inc] at d
  apply Along.cancel h
  rw [r,along_inc]
  exact divides ((polynomialLink π).pow (axis_rel π) _) (pow_ne_zero _ (axis_nonzero K)) w d

def pairsRing (π : Place S K L) : Subring (Rat K × Rat L) where
  carrier := {u | RatRel π u.1 u.2}
  zero_mem' := RatRel.zero _
  one_mem' := RatRel.one _
  add_mem' := fun {_ _} h k => RatRel.add h k
  neg_mem' := fun {_} h => RatRel.neg h
  mul_mem' := fun {_ _} h k => RatRel.mul h k

def left (π : Place S K L) : pairsRing π →+* Rat K :=
  (RingHom.fst _ _).comp (pairsRing π).subtype
def right (π : Place S K L) : pairsRing π →+* Rat L :=
  (RingHom.snd _ _).comp (pairsRing π).subtype

theorem translated_rel {w : Fin (m+1) → Rat K} {w' : Fin (m+1) → Rat L}
    (v : RatRel π a a') (l : ∀ i, RatRel π (w i) (w' i)) (i : Fin (m+1)) :
    RatRel π (translated a w i) (translated a' w' i) := by
  let F : Fin (m+1) → pairsRing π := fun i => ⟨(w i,w' i),l i⟩
  let c : pairsRing π := ⟨(a,a'),v⟩
  have g (z : pairsRing π) : RatRel π (left π z) (right π z) := z.property
  have k := g (translated c F i)
  rw [← Function.comp_apply (f:=left π),← Function.comp_apply (f:=right π),
    translated_map,translated_map] at k
  exact k

end
end EPI.Incidence.Coble.Deform
