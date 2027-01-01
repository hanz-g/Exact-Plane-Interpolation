import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Kaehler.Basic

/-! I, 2.6. Calculating the normal projection on crossing charts. -/

namespace EPI.Incidence.NormalDirections
noncomputable section
set_option autoImplicit false
open TrivSqZeroExt
open scoped DualNumber
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

section
/-! I, 2.6. The derivation of a first-order change of charts and its cocycle law. -/
/-- The coefficient of epsilon in a transition which induces the
identity on the central surface. -/
def transitionDerivation (g : DualNumber A →ₐ[k] DualNumber A)
    (h : ∀ x, fst (g x) = fst x) : Derivation k A A := by
  let f : A →ₗ[k] A :=
    { toFun := fun a => snd (g (inl a))
      map_add' := by intro a b; rw [inl_add,map_add,snd_add]
      map_smul' := by
        intro c a
        change snd (g (inl (c • a))) = c • snd (g (inl a))
        rw [inl_smul,map_smul]
        rfl }
  refine Derivation.mk' f ?_
  intro a b
  change snd (g (inl (a*b))) = a * snd (g (inl b)) + b * snd (g (inl a))
  rw [inl_mul,map_mul,DualNumber.snd_mul,h,h,fst_inl,fst_inl,mul_comm b]

theorem transition_value (g : DualNumber A →ₐ[k] DualNumber A)
    (h : ∀ x, fst (g x) = fst x) (e : g ε = ε) (x : DualNumber A) :
    snd (g x) = snd x + transitionDerivation g h (fst x) := by
  have p : x = (inl (fst x) : DualNumber A) + inl (snd x) * ε := by
    apply TrivSqZeroExt.ext <;> simp
  change snd (g x) = snd x + snd (g (inl (fst x)))
  conv_lhs => rw [p]
  rw [map_add,map_mul,e,snd_add,DualNumber.snd_mul,DualNumber.snd_eps,DualNumber.fst_eps,
    mul_one,mul_zero,add_zero,h,fst_inl,add_comm]

theorem transition_comp (g l : DualNumber A →ₐ[k] DualNumber A)
    (h : ∀ x, fst (g x) = fst x) (a : ∀ x, fst (l x) = fst x) (e : g ε = ε) :
    transitionDerivation (g.comp l) (fun x => (h (l x)).trans (a x)) =
      transitionDerivation g h + transitionDerivation l a := by
  ext x
  change snd (g (l (inl x))) = snd (g (inl x)) + snd (l (inl x))
  rw [transition_value g h e,a,fst_inl,add_comm]
  rfl
end

section
/-! I, 2.6. The section obstruction is the normal projection of the change of charts. -/
variable (g : DualNumber A →ₐ[k] DualNumber A)
  (h : ∀ x, fst (g x) = fst x) (e : g ε = ε)

abbrev equationIdeal (x : A) : Ideal A := Ideal.span {x}

abbrev onCurve (x : A) : A →+* A ⧸ equationIdeal x := Ideal.Quotient.mk _

theorem equation_zero (x : A) : onCurve x x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- Changing the line frame contributes a multiple of the equation. -/
theorem normal_frame (D : Derivation k A A) (u x : A) :
    onCurve x (D (u*x)) = onCurve x u * onCurve x (D x) := by
  rw [D.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,equation_zero,zero_mul,add_zero]

include e in
/-- On a chart overlap, the restricted lifting error is precisely the
normal projection of the transition derivation, up to the displayed
coboundary of the choices of lifts. -/
theorem restricted_error (X Y U : DualNumber A) (r : A)
    (a : g X = U * Y + inr r) :
    onCurve (fst Y) r =
      onCurve (fst Y) (transitionDerivation g h (fst X)) +
      onCurve (fst Y) (snd X) - onCurve (fst Y) (fst U) * onCurve (fst Y) (snd Y) := by
  have q := (transition_value g h e X).symm.trans (congrArg snd a)
  rw [snd_add,DualNumber.snd_mul,snd_inr] at q
  have b := congrArg (onCurve (fst Y)) q
  rw [map_add,map_add,map_add,map_mul,map_mul,equation_zero,mul_zero,add_zero] at b
  rw [add_comm (onCurve _ (transitionDerivation _ _ _)),b,add_comm,add_sub_cancel_right]

include e in
theorem horizontal_error (x y : A) (U : DualNumber A) (r : A)
    (a : g (inl x) = U * inl y + inr r) :
    onCurve y r = onCurve y (transitionDerivation g h x) := by
  have z := restricted_error g h e (inl x) (inl y) U r a
  rw [fst_inl,fst_inl,snd_inl,snd_inl,map_zero,mul_zero,add_zero,sub_zero] at z
  exact z
end

section
/-! I, 2.6. Exactness of the normal projection on a crossing chart. -/
variable (k) {J H : Type*} (x : J → A)

/-- Local normal projection, in frames dual to the equations. -/
def projection :
    Derivation k A A →ₗ[A] ((j : J) → A ⧸ equationIdeal (x j)) where
  toFun D j := onCurve (x j) (D (x j))
  map_add' D E := funext fun j => map_add (onCurve (x j)) _ _
  map_smul' c D := by
    funext j
    change onCurve (x j) (c * D (x j)) = c • onCurve (x j) (D (x j))
    rw [map_mul]
    rfl

variable {k}

def PreservesComponents (D : Derivation k A A) : Prop :=
  ∀ j, ∀ a ∈ equationIdeal (x j), D a ∈ equationIdeal (x j)

theorem logarithmic_kernel (D : Derivation k A A) :
    D ∈ LinearMap.ker (projection k x) ↔ PreservesComponents x D := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h j a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    have u := Ideal.Quotient.eq_zero_iff_mem.mp
      (show onCurve (x j) (D (x j)) = 0 from congrFun h j)
    rw [D.leibniz,smul_eq_mul,smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
      (Ideal.mul_mem_left _ _ u)
  · intro h
    funext j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h j (x j) (Ideal.subset_span rfl))

/-- On a normal crossing chart the component differentials are
different members of one basis. The construction simultaneously lifts
any list of normal sections, including the case of two axes meeting. -/
theorem projection_surjective (b : Module.Basis H A (KaehlerDifferential k A))
    (e : J ↪ H) (h : ∀ j, KaehlerDifferential.D k A (x j) = b (e j)) :
    Function.Surjective (projection k x) := by
  classical
  intro q
  choose a ha using fun j => Ideal.Quotient.mk_surjective (q j)
  let vals := Function.extend e a (fun _ => 0)
  let f := b.constr A vals
  refine ⟨KaehlerDifferential.linearMapEquivDerivation k A f, ?_⟩
  funext j
  change onCurve (x j) (f (KaehlerDifferential.D k A (x j))) = q j
  rw [h,show f (b (e j)) = _ from b.constr_basis A vals (e j)]
  exact (congrArg (onCurve (x j)) (e.injective.extend_apply a _ j)).trans (ha j)
end

end
end EPI.Incidence.NormalDirections
