import EPIPaperICommonPlumbingFunctor
import TauCeti.RingTheory.AdicCompletion.Noetherian

/-! I, §7.1. A principal closed fibre remains the cut by the same parameter after completion. -/

namespace EPI.FastChain.Plumbing
noncomputable section
set_option autoImplicit false
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K]
    {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A}
open PowerSeries

section
/-! I, §7.1. A surjective local map stays surjective after completion. -/
open Specialization
variable [IsNoetherianRing A] [IsLocalRing A]
variable [IsNoetherianRing B] [IsLocalRing B]
    {l : A →+* B} (h : Function.Surjective l)

def closedMap (h : Function.Surjective l) : formalRing A →+* formalRing B :=
  onCompletion (map_maximalIdeal_of_surjective l h).le

omit [IsNoetherianRing A] [IsNoetherianRing B] in
theorem closedMap_of (a : A) :
    closedMap h (algebraMap A (formalRing A) a) = algebraMap B (formalRing B) (l a) :=
  original _ _

theorem maps_maximal :
    (maximalIdeal (formalRing A)).map (closedMap h) = maximalIdeal (formalRing B) := by
  have w : (closedMap h).comp (algebraMap A (formalRing A)) =
      (algebraMap B (formalRing B)).comp l := RingHom.ext (closedMap_of h)
  rw [AdicCompletion.maximalIdeal_eq_map,AdicCompletion.maximalIdeal_eq_map,Ideal.map_map,w,
    ← Ideal.map_map,map_maximalIdeal_of_surjective l h]

theorem closed_surjective : Function.Surjective (closedMap h) := by
  have : IsHausdorff ((maximalIdeal (formalRing A)).map (closedMap h)) (formalRing B) := by
    rw [maps_maximal];infer_instance
  apply surjective_of_mk_map_comp_surjective (I:=maximalIdeal (formalRing A))
  rw [maps_maximal]
  intro v
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨b,k⟩ := near 1 y
  obtain ⟨a,rfl⟩ := h b
  rw [pow_one] at k
  refine ⟨algebraMap A (formalRing A) a,?_⟩
  rw [RingHom.comp_apply,closedMap_of]
  exact (Ideal.Quotient.eq.mpr k).symm
end

section
/-! I, §7.1. The completed map has the same principal parameter as kernel. -/
open Specialization
variable [IsNoetherianRing A] [IsLocalRing A]
variable [IsLocalRing B]
    {l : A →+* B} (h : Function.Surjective l)

theorem closed_kernel {t : A} (d : ∀ a, l a = 0 ↔ t ∣ a) (x : formalRing A) :
    closedMap h x = 0 ↔ algebraMap A (formalRing A) t ∣ x := by
  let i := algebraMap A (formalRing A)
  constructor
  · intro b
    apply Ideal.mem_span_singleton.mp
    apply closed_ideal
    intro n
    obtain ⟨a,v⟩ := near n x
    have z : l a ∈ (maximalIdeal B)^n := by
      rw [in_power,map_sub,sub_eq_zero] at v
      have y := reads_reduction (map_maximalIdeal_of_surjective l h).le n x
      rw [v] at y
      have g := congrArg (AdicCompletion.evalₐ (maximalIdeal B) n) b
      rw [map_zero] at g
      exact Ideal.Quotient.eq_zero_iff_mem.mp (y.symm.trans g)
    rw [← map_maximalIdeal_of_surjective l h,← Ideal.map_pow,
      Ideal.mem_map_iff_of_surjective l h] at z
    obtain ⟨w,vw,ew⟩ := z
    refine ⟨i (a-w),Ideal.mem_span_singleton.mpr (map_dvd i ((d _).mp ?_)),?_⟩
    · rw [map_sub,ew,sub_self]
    have t' : i w ∈ (maximalIdeal (formalRing A))^n := by
      rw [AdicCompletion.maximalIdeal_eq_map,← Ideal.map_pow]
      exact Ideal.mem_map_of_mem i vw
    rw [map_sub,sub_sub_eq_add_sub,add_sub_right_comm]
    exact add_mem v t'
  rintro ⟨u,rfl⟩
  rw [map_mul,closedMap_of,(d _).mpr dvd_rfl,map_zero,zero_mul]
end

section
/-! I, §7.1. Place a principal closed fibre in the lifting argument via its ordered completed chart. -/
open Specialization
variable [IsNoetherianRing A] [IsLocalRing A]
variable [IsNoetherianRing B] [IsLocalRing B]
    {l : A →+* B} (h : Function.Surjective l)
    {r : PowerSeries K →+* A} (d : ∀ a, l a = 0 ↔ r X ∣ a)
    (e : formalRing B ≃+* SpecialChart K)

def completedBase (r : PowerSeries K →+* A) :=
  (algebraMap A (formalRing A)).comp r

def nodeMap (h : Function.Surjective l) (e : formalRing B ≃+* SpecialChart K) :=
  e.toRingHom.comp (closedMap h)

omit [IsNoetherianRing A] [IsNoetherianRing B] in
theorem nodeMap_of (x : A) :
    nodeMap h e (algebraMap A (formalRing A) x) =
      e (algebraMap B (formalRing B) (l x)) := by
  rw [nodeMap,RingHom.comp_apply,closedMap_of]
  rfl

include d in
theorem completed_cut (c : ∀ b : K, constantCoeff (nodeBranch K 0
    (e (algebraMap B (formalRing B) (l (r (C b)))))) = b) :
    Cut (completedBase r) (nodeMap h e) := by
  refine ⟨e.surjective.comp (closed_surjective h),fun a => ?_,fun b => ?_⟩
  · change e (closedMap h a) = 0 ↔ algebraMap A (formalRing A) (r X) ∣ a
    rw [EmbeddingLike.map_eq_zero_iff,closed_kernel h d]
  rw [completedBase,RingHom.comp_apply,nodeMap_of]
  exact c _
end

end
end EPI.FastChain.Plumbing
