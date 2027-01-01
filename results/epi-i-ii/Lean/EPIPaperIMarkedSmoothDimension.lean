import EPIPaperIMarkedSmoothParameter
import EPIPaperIMarkedSmoothSurvive

/-! Simultaneous independent equations give a regular quotient with exactly the expected dimension. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential
variable {K P Q : Type*} [Field K] [CommRing P] [CommRing Q] {ι κ : Type*}

attribute [local instance] RingHom.ker_isPrime

variable {g : ι → P} {ρ : P →+* K}

theorem Onto.partial_dim [IsRegularLocalRing P] (h : Onto ρ g)
    (r : Function.Surjective ρ) (s : Finset ι) :
    IsRegularLocalRing (P ⧸ part g s) ∧
    ringKrullDim (P ⧸ part g s) + s.card = ringKrullDim P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [part,Finset.coe_empty,Set.image_empty,Ideal.span_empty,Finset.card_empty,
      Nat.cast_zero,add_zero]
    exact ⟨(RingEquiv.quotientBot P).isRegularLocalRing_iff.mpr inferInstance,
      ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot P)⟩
  | @insert i s hi ih =>
    have := ih.1
    obtain ⟨v,w,z,u,t⟩ := h.survive r hi
    obtain ⟨m,n⟩ := regular_parameter v z _ w u t
    have e := DoubleQuot.quotQuotEquivQuotSup (part g s) (Ideal.span {g i})
    rw [Ideal.map_span,Set.image_singleton] at e
    have f : part g (insert i s) = part g s ⊔ Ideal.span {g i} := by
      rw [part,Finset.coe_insert,Set.image_insert_eq,Ideal.span_insert,sup_comm]
    rw [f,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_comm _ (1:_),
      ← add_assoc,← ringKrullDim_eq_of_ringEquiv e,n]
    exact ⟨e.isRegularLocalRing_iff.mp m,ih.2⟩

theorem Onto.dimension [IsRegularLocalRing P] [Fintype ι] (h : Onto ρ g)
    (r : Function.Surjective ρ) {J : Ideal P} (e : J = Ideal.span (Set.range g)) :
    IsRegularLocalRing (P ⧸ J) ∧ ringKrullDim (P ⧸ J) + Fintype.card ι = ringKrullDim P := by
  rw [e]
  have q := h.partial_dim r Finset.univ
  rw [part,Finset.coe_univ,Set.image_univ,Finset.card_univ] at q
  exact q

end
end EPI.Incidence.Coble.MarkedSmooth
