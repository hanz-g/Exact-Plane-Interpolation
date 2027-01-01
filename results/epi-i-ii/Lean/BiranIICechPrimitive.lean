import BiranIICechAgreement

/-! Vanishing of degree one for a refinement is enough; there is
    no need to assume that the original two members are acyclic.
    All cochains are written in one rational trivialization. -/
namespace BiranII
noncomputable section
variable {K L ρ : Type*} [Field K] [Field L] [Algebra K L]
  (R : ρ → CoefficientChart K L) (S : ρ → Set (Submodule K L))

theorem hone_iff :
    Subsingleton (cechHOne R S) ↔
      ∀ x ∈ cyclesOne R S, ∃ y ∈ singlesSpace R, deltaZero K L ρ y = x := by
  constructor
  · intro h x hx
    have e : (Submodule.Quotient.mk (⟨x,hx⟩ : cyclesOne R S) : cechHOne R S) = 0 := h.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp e
  intro h
  refine ⟨?_⟩
  rintro ⟨x⟩ ⟨y⟩
  have hx : (Submodule.Quotient.mk x : cechHOne R S) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (h x.val x.property)
  have hy : (Submodule.Quotient.mk y : cechHOne R S) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (h y.val y.property)
  exact hx.trans hy.symm

theorem regular_difference (h : Subsingleton (cechHOne R S)) (z : ρ → L)
    (hz : ∀ i j, z j - z i ∈ pairSection R S i j) [Nonempty ρ] :
    ∃ a : L, ∀ i, z i - a ∈ localSection R i := by
  have e : deltaZero K L ρ z ∈ cyclesOne R S := by
    refine ⟨(mem_faces R S _).mpr hz,?_⟩
    change deltaOne K L ρ (deltaZero K L ρ z) = 0
    funext i j k
    change (z k - z j) - (z k - z i) + (z j - z i) = 0
    ring
  obtain ⟨w,hw,he⟩ := (hone_iff R S).mp h _ e
  rw [singlesSpace,Submodule.mem_pi] at hw
  obtain ⟨t⟩ := ‹Nonempty ρ›
  refine ⟨z t - w t,fun i => ?_⟩
  have p : w i - w t = z i - z t := congrFun (congrFun he t) i
  have q : z i - (z t - w t) = w i := by rw [show z i - (z t - w t) = z i - z t + w t by ring,← p,sub_add_cancel]
  rw [q]
  exact hw i (Set.mem_univ _)

end
end BiranII
