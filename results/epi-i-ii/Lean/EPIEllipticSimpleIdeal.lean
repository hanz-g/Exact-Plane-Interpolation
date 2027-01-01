import EPIPaperICommonGermTwoSheets

/-! A rational principal ideal has a linear division operator. The generator need not be regular for the upper bound on jet cost. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false

open Finset Module LinearMap
variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A]
    {x : A} {I : Ideal A}

def SimpleIdeal (K : Type*) [Field K] [Algebra K A] (I : Ideal A) : Prop :=
  ∃ (p : A →ₐ[K] K) (t : A), I = RingHom.ker p.toRingHom ∧ I = Ideal.span {t}

theorem SimpleIdeal.division (h : SimpleIdeal K I) :
    ∃ (p : A →ₗ[K] K) (t : A) (d : A →ₗ[K] A), t ∈ I ∧
      ∀ y, y = algebraMap K A (p y) + t * d y := by
  obtain ⟨p,t,e,f⟩ := h
  let a := LinearMap.mulLeft K t
  let g : A →ₗ[K] A := LinearMap.id - (Algebra.linearMap K A).comp p.toLinearMap
  have k : ∀ x, g x ∈ LinearMap.range a := by
    intro x
    have v : g x ∈ I := by
      rw [e,RingHom.mem_ker]
      change p (x - algebraMap K A (p x)) = 0
      rw [map_sub,p.commutes,Algebra.algebraMap_self_apply,sub_self]
    rw [f,Ideal.mem_span_singleton] at v
    obtain ⟨b,r⟩ := v
    exact ⟨b,r.symm⟩
  let u := g.codRestrict (LinearMap.range a) k
  obtain ⟨v,r⟩ := a.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr a.surjective_rangeRestrict)
  refine ⟨p.toLinearMap,t,v.comp u,f.symm ▸ Ideal.mem_span_singleton_self _,fun y => ?_⟩
  have j := congrArg Subtype.val (DFunLike.congr_fun r (u y))
  change t * v (u y) = y - algebraMap K A (p y) at j
  exact (sub_eq_iff_eq_add'.mp j.symm)

end
end EPI.Elliptic
