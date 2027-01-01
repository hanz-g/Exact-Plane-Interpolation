import EPIPaperIAlgebraicGermPolynomial

/-! A square completion gives a genuine smooth algebraic curve germ in one additional variable. -/
namespace EPI.Incidence.Coble.AlgebraicGerm
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Implicit
open EPI.Incidence.Coble.MarkedSmooth
open IsLocalRing
universe u
variable {K : Type u} [Field K] {ι κ : Type}
variable {F : κ → Expression ι} {x : ι → K}

open MarkedSlice
attribute [local instance] RingHom.ker_isPrime
variable {A : Type u} [CommRing A]

theorem put_reduce (w : ι → K) (a : Pol K ι) :
    (put (liftK K) 0 (vary x w) a).fst = center x a := by
  have q : (red K).comp (put (liftK K) 0 (vary x w)) = center x := by
    apply MvPolynomial.ringHom_ext
    · intro y
      rw [RingHom.comp_apply,put_c,center,put_c]
      rfl
    rintro (_|i)
    · rw [RingHom.comp_apply,put,MvPolynomial.eval₂Hom_X',center,put,MvPolynomial.eval₂Hom_X']
      rfl
    rw [RingHom.comp_apply,put,MvPolynomial.eval₂Hom_X',center,put,MvPolynomial.eval₂Hom_X']
    rfl
  exact DFunLike.congr_fun q a

theorem parameters (h : Function.Surjective (differential F x)) :
    Parameters (center x) (relations F x)
      (algebraMap (Pol K ι) (Local (center x)) ∘ constraint F x) := by
  refine ⟨?_,?_⟩
  · rw [extend,relations,Ideal.map_span,← Set.range_comp]
  intro y
  obtain ⟨w,rfl⟩ := h y
  obtain ⟨l,b,t⟩ := lift_motion (center x) _ (put_reduce w)
  refine ⟨l,t,fun i => ?_⟩
  rw [Function.comp_apply,b,constraint_value,formula]
  apply TrivSqZeroExt.ext
  · exact sub_self _
  exact sub_zero _

theorem curve [Fintype ι] [Fintype κ] [PerfectField K]
    (h : Function.Bijective (differential F x)) :
    SmoothGerm (center x) (relations F x) 1 := by
  apply (parameters h.2).open_smooth (center_onto x)
  rw [Fintype.card_option,equal_size h,add_comm]

end
end EPI.Incidence.Coble.AlgebraicGerm
