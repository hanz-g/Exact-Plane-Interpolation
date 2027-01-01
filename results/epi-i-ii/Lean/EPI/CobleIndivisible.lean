import EPI.CoblePrimitive

/-! Primitive future null vectors cannot be sums of two nonzero future vectors. With a strict projection bound this rules out effective decompositions. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K} {z : Div}

theorem Primitive.indivisible (u : Primitive z) (h : Future a) (t : Future b)
    (e : z = a+b) : False := by
  have m := u.square
  rw [e,norm_add] at m
  have x := h.2
  have y := t.2
  have k := h.pairing t
  have v : pair z a = 0 := by
    rw [e,pair_add,commute b,← norm]
    omega
  obtain ⟨q,g,r⟩ := u.coordinate h v
  have l := congrArg Prod.fst e
  rw [Prod.fst_add] at l
  have s := congrArg Prod.fst r
  change a.1 = q*z.1 at s
  nlinarith [u.degree,t.1]

theorem Primitive.sum (u : Primitive z) (h : Cone a) (t : Cone b)
    (e : z = a+b) : a = 0 ∨ b = 0 := by
  rcases h with rfl|h
  · exact Or.inl rfl
  exact Or.inr (t.resolve_right (fun k => u.indivisible h k e))

def Integral (v : Ten → K × K) (a : Div) :=
  Effective v a ∧ a ≠ 0 ∧ ∀ ⦃b c⦄, Effective v b → Effective v c → a = b+c → b = 0 ∨ c = 0

theorem projection_nonzero (u : Primitive (projection a)) : a ≠ 0 := by
  intro h
  have l := u.degree
  rw [h,project_zero] at l
  exact (lt_irrefl (0:ℤ)) l

theorem StrictBound.integral (p : StrictBound v) (s : Effective v a)
    (u : Primitive (projection a)) : Integral v a := by
  refine ⟨s,projection_nonzero u,?_⟩
  intro b c g h e
  by_contra! t
  exact u.indivisible (p g t.1) (p h t.2) (by rw [e,project_add])

theorem Effective.component_or_zero (h : Effective v a) :
    a = 0 ∨ ∃ b c, Component v b ∧ Effective v c ∧ a = b+c := by
  have t : Effective v a ∧ (a = 0 ∨ ∃ b c, Component v b ∧ Effective v c ∧ a = b+c) := by
    refine h.induction (P:=fun x => Effective v x ∧ (x = 0 ∨
      ∃ b c, Component v b ∧ Effective v c ∧ x = b+c)) ⟨Effective.zero _,Or.inl rfl⟩ ?_ ?_
    · exact fun x s => ⟨s.effective,Or.inr ⟨x,0,s,Effective.zero _,(add_zero _).symm⟩⟩
    intro x y r s
    rcases r.2 with x0|⟨b,c,g,l,e⟩
    · rwa [x0,zero_add]
    refine ⟨r.1.add s.1,Or.inr ⟨b,c+y,g,l.add s.1,?_⟩⟩
    rw [e,add_assoc]
  exact t.2

theorem Integral.component (h : Integral v a) : Component v a := by
  obtain ⟨b,c,t,g,e⟩ := h.1.component_or_zero.resolve_left h.2.1
  have y := (h.2.2 t.effective g e).resolve_left t.nonzero
  rwa [e,y,add_zero]

end
end EPI.Incidence.Coble
