import EPIPaperICommonCompletionJets

/-! I, §7.1. The completed ring of a paired jet system and comparison with its localization. -/

namespace EPI.FastChain.Completion
noncomputable section
set_option autoImplicit false
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K]
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] {I : Ideal A} {J : Ideal B} {L : Ideal C}

section
/-! I, §7.1. Exact paired jets give the completed node algebra, with both branch maps specified. -/
open PowerSeries
variable {f g : A →+* PowerSeries K} {x y : PowerSeries K} {n m : ℕ}
open AdicCompletion
namespace TwoJets
variable (d : TwoJets I f g)

theorem injective : Function.Injective d.toNode := by
  intro x y e
  refine ext_evalₐ fun i => ?_
  obtain ⟨a,u⟩ := Ideal.Quotient.mk_surjective (evalₐ I i x)
  obtain ⟨b,v⟩ := Ideal.Quotient.mk_surjective (evalₐ I i y)
  rw [← u,← v,d.order_eq,← extension_rep d.fst x _ _ u.symm,
    ← extension_rep d.fst y _ _ v.symm,← extension_rep d.snd x _ _ u.symm,
    ← extension_rep d.snd y _ _ v.symm,← d.left,← d.left,← d.right,← d.right,e]
  exact ⟨rfl,rfl⟩

theorem surjective : Function.Surjective d.toNode := by
  intro t
  choose a u v using fun i => d.onto i _ _ (same_constant t)
  have c : IsAdicCauchy I A a := by
    intro i j h
    rw [show (I^i • ⊤ : Submodule A A) = I^i from by simp]
    exact (d.order_eq (n:=i) _ _).mpr ⟨(u i).trans (drop h (u j)).symm,
      (v i).trans (drop h (v j)).symm⟩
  let b : AdicCauchySequence I A := ⟨a,c⟩
  refine ⟨AdicCompletion.mk I A b,nodeBranch_ext ?_ ?_⟩
  · rw [d.left]
    exact all_orders (fun i => (extension_rep d.fst _ _ _ (evalₐ_mk I i b)).trans (u i))
  rw [d.right]
  exact all_orders (fun i => (extension_rep d.snd _ _ _ (evalₐ_mk I i b)).trans (v i))

def equiv : AdicCompletion I A ≃+* SpecialChart K where
  toEquiv := Equiv.ofBijective d.toNode ⟨d.injective,d.surjective⟩
  map_add' x y := by
    change d.toNode (x+y) = d.toNode x + d.toNode y
    apply nodeBranch_ext
    · rw [d.left,map_add,map_add,d.left,d.left]
    rw [d.right,map_add,map_add,d.right,d.right]
  map_mul' x y := by
    change d.toNode (x*y) = d.toNode x * d.toNode y
    apply nodeBranch_ext
    · rw [d.left,map_mul,map_mul,d.left,d.left]
    rw [d.right,map_mul,map_mul,d.right,d.right]

theorem reads (a : A) :
    nodeBranch K 0 (d.equiv (algebraMap A (AdicCompletion I A) a)) = f a ∧
    nodeBranch K 1 (d.equiv (algebraMap A (AdicCompletion I A) a)) = g a :=
  ⟨(d.left _).trans (extension_of d.fst _),(d.right _).trans (extension_of d.snd _)⟩

end TwoJets
end

section
/-! I, §7.1. Passing to the stalk at a closed point preserves every finite jet and both expansion maps. -/
open PowerSeries
variable {f g : A →+* PowerSeries K} {u v : B →+* PowerSeries K} {l : A →+* B}

/-- A change of rings preserving all quotients by the powers of the ideal. -/
structure OnJets (I : Ideal A) (J : Ideal B) (l : A →+* B) : Prop where
  gen : I.map l = J
  order : ∀ n a, l a ∈ J^n ↔ a ∈ I^n
  onto : ∀ n b, ∃ a, Ideal.Quotient.mk (J^n) (l a) = Ideal.Quotient.mk (J^n) b

theorem at_maximal (I : Ideal A) [I.IsMaximal] (B : Type u) [CommRing B]
    [Algebra A B] [IsLocalization.AtPrime B I] [IsLocalRing B] :
    OnJets I (maximalIdeal B) (algebraMap A B) := by
  refine ⟨IsLocalization.AtPrime.map_eq_maximalIdeal _ _,fun n a => ?_,fun n b => ?_⟩
  · change a ∈ (maximalIdeal B ^ n).under A ↔ _
    rw [IsLocalization.AtPrime.under_maximalIdeal_pow I]
  obtain ⟨x,hx⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdealPow I B n).surjective
    (Ideal.Quotient.mk _ b)
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨t,hx⟩

theorem OnJets.continuous (h : OnJets I J l) (d : ContinuousAtIdeal I f)
    (e : ∀ a, u (l a) = f a) : ContinuousAtIdeal J u := by
  intro n b hb
  have a : J^n ≤ (Ideal.span {X^n}).comap u := by
    rw [← h.gen,← Ideal.map_pow,Ideal.map_le_iff_le_comap]
    intro t ht
    change u (l t) ∈ Ideal.span {X^n}
    rw [e,Ideal.mem_span_singleton]
    exact d _ _ ht
  exact Ideal.mem_span_singleton.mp (a hb)
end

end
end EPI.FastChain.Completion
