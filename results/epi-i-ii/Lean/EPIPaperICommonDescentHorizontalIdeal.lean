import EPIPaperICommonDescentTwoGenerators

/-! I, §§7.1 and 7.5. The horizontal graph identifies the full character with the kernel of evaluation in the coarse completed stalk. -/

namespace EPI.FastChain.Descent
noncomputable section
set_option autoImplicit false
open IsLocalRing EPI.Incidence.Coble.TwistedNode Plumbing
universe u
variable {K : Type u} [Field K] {A : Type u} [CommRing A]
    {r : PowerSeries K →+* A} {f : A →+* SpecialChart K}
    {x y : A} {m j d : ℕ} {ξ : K}
    (s : Uniformization r f x y m) (h : IsPrimitiveRoot ξ m)
attribute [local instance] weightModule

section
/-! I, §7.1. Multiply the character module by the graph equation to obtain the two generators of the coarse section ideal. -/
/-- The opposite character cutting out the horizontal graph. -/
def graph (l : j + d = m) : weight s h d :=
  front s h d - back s h ((add_comm d j).trans l)

theorem graph_eq (l : j + d = m) :
    (graph s h l).val = graphEquation K m j := by
  rw [graphEquation,show m-j = d by omega]
  rfl

theorem graph_front (l : j + d = m) :
    pair s h l (graph s h l) (front s h j) = x - r s.q.toPowerSeries ^ j := by
  apply s.inj
  rw [pair_apply,graph_eq,map_sub,s.left,map_pow,s.uniformizer,
    graphEquation_factor_left m j (by omega),mul_comm]
  rfl

theorem graph_back (l : j + d = m) :
    pair s h l (graph s h l) (back s h l) = r s.q.toPowerSeries ^ d - y := by
  apply s.inj
  rw [pair_apply,graph_eq,map_sub,s.right,map_pow,s.uniformizer]
  have e := graphEquation_factor_right (K:=K) m j (by omega)
  rw [show m-j = d by omega,neg_mul] at e
  rw [← neg_sub,e,neg_neg,mul_comm]
  rfl

theorem graph_span (c : Cut r f) (l : j + d = m) :
    LinearMap.range (pair s h l (graph s h l)) =
      Ideal.span {x - r s.q.toPowerSeries ^ j,r s.q.toPowerSeries ^ d - y} := by
  rw [pair_span s h c,graph_front,graph_back]

theorem graph_injective (l : j + d = m) (u : 0 < j) (v : 0 < d) :
    Function.Injective (pair s h l (graph s h l)) :=
  pair_inj s h l (by rw [graph_eq];exact graphEquation_nonzero _ _ u (by omega))
end

section
/-! I, §7.1. A graph section of any prescribed intermediate position, with coordinates in the chosen disk parameter. -/
theorem equation : x * y = r (s.q.toPowerSeries ^ m) := by
  apply s.inj
  rw [map_mul,s.left,s.right,← mul_pow,s.base,map_pow,reparam_root]
  rfl

include s in
theorem base_inj : Function.Injective r := by
  intro a b e
  apply reparam_inj s.q
  rw [← s.base,← s.base,e]

theorem graph_point_of_presentation (p : Presented r x y (s.q.toPowerSeries^m))
    (l : j + d = m) (a : 0 < j) (b : 0 < d) :
    ∃ ρ : A →+* PowerSeries K, (∀ z, ρ (r z) = z) ∧
      ρ x = s.q.toPowerSeries^j ∧ ρ y = s.q.toPowerSeries^d := by
  let I := maximalIdeal (PowerSeries K)
  have : IsAdicComplete I (PowerSeries K) := by
    unfold I
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  have v : s.q.toPowerSeries ∈ I := by
    unfold I
    rw [PowerSeries.maximalIdeal_eq_span_X,Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
    exact s.q.constantCoeff_toPowerSeries
  let w : Fin 2 → PowerSeries K := ![s.q.toPowerSeries^j,s.q.toPowerSeries^d]
  obtain ⟨φ,c,h⟩ := evaluate_two (I:=I) (RingHom.id (PowerSeries K)) w (by
    intro i
    fin_cases i
    · exact I.pow_mem_of_mem v j a
    exact I.pow_mem_of_mem v d b)
  have z : φ (relation (s.q.toPowerSeries^m)) = 0 := by
    rw [relation,map_sub,map_mul,h,h,c]
    exact sub_eq_zero.mpr ((pow_add _ j d).symm.trans (congrArg (s.q.toPowerSeries ^ ·) l))
  let ψ := Ideal.Quotient.lift (Ideal.span {relation (s.q.toPowerSeries^m)}) φ
    (show Ideal.span {relation (s.q.toPowerSeries^m)} ≤ RingHom.ker φ from
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr z))
  let θ := ψ.comp p.e.symm.toRingHom
  have t (a : Ambient K) : θ (p.projection a) = φ a := by
    change ψ (p.e.symm (p.e _)) = _
    rw [RingEquiv.symm_apply_apply]
    rfl
  obtain ⟨_,a,b,k⟩ := p.project
  exact ⟨θ,fun v => by rw [← a,t];exact c _,(congrArg θ b.symm).trans ((t _).trans (h 0)),
    (congrArg θ k.symm).trans ((t _).trans (h 1))⟩
end

section
/-! I, §7.1. Nakayama identifies the full graph ideal from its two coordinate equations. -/
variable [IsLocalRing A] [IsNoetherianRing A]

theorem graph_kernel (c : Cut r f) {ρ : A →+* PowerSeries K}
    (z : ∀ u, ρ (r u) = u) (u : ρ x = s.q.toPowerSeries^j)
    (v : ρ y = s.q.toPowerSeries^d) :
    RingHom.ker ρ = Ideal.span {x - r s.q.toPowerSeries^j,r s.q.toPowerSeries^d - y} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
      (ringJacobson_eq_maximalIdeal A).ge
    have t (w : A) (m : w ∈ maximalIdeal A) (b : A) :
        w * (b - r (ρ b)) ∈ maximalIdeal A • RingHom.ker ρ :=
      Submodule.smul_mem_smul m (show b - r (ρ b) ∈ RingHom.ker ρ from by
        rw [RingHom.mem_ker,map_sub,z,sub_self])
    have l : x ∈ maximalIdeal A := by
      intro a
      have g := (a.map f).map (nodeBranch K 1)
      rw [first_axis s,other_axis one_ne_zero] at g
      exact not_isUnit_zero g
    have w : y ∈ maximalIdeal A := by
      intro a
      have g := (a.map f).map (nodeBranch K 0)
      rw [second_axis s,other_axis zero_ne_one] at g
      exact not_isUnit_zero g
    intro a ha
    rw [RingHom.mem_ker] at ha
    obtain ⟨k,b,e,g,rfl⟩ := c.split (first_axis s) (second_axis s) a
    refine Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_pair.mpr ⟨r (ρ b),-r (ρ e),rfl⟩,_,
      add_mem (add_mem (t x l b) (t y w e)) (t _ c.nonunit g),?_⟩
    have a₁ := congrArg r ha
    simp only [map_add,map_mul,z,u,v,map_pow,map_zero] at a₁
    linear_combination -a₁
  rintro a (rfl|e)
  · rw [SetLike.mem_coe,RingHom.mem_ker,map_sub,map_pow,z,u,sub_self]
  rw [Set.mem_singleton_iff] at e
  rw [e,SetLike.mem_coe,RingHom.mem_ker,map_sub,map_pow,z,v,sub_self]
end

section
/-! I, §7.1. The ideal of the section in the coarse completed stalk is the full character module via multiplication by the horizontal equation. -/
variable [IsLocalRing A] [IsNoetherianRing A]

/-- The graph yields the desired character on the regular chart, and the
pushforward of its ideal is exactly the ideal of the coarse section. -/
structure Graph (s : Uniformization r f x y m) (h : IsPrimitiveRoot ξ m) (j d : ℕ) where
  ρ : A →+* PowerSeries K
  base : ∀ z, ρ (r z) = z
  u : ρ x = s.q.toPowerSeries^j
  v : ρ y = s.q.toPowerSeries^d
  coeff : weight s h j ≃ₗ[A] RingHom.ker ρ
  formula : ∀ v, s.φ (coeff v).val = graphEquation K m j * v.val

theorem graph_point (c : Cut r f) {z : PowerSeries K}
    (p : Presented r x y z) (e : x*y = r z) (l : j + d = m) (a : 0 < j) (b : 0 < d) :
    Nonempty (Graph s h j d) := by
  have eq := (base_inj s) (e.symm.trans (equation s))
  subst z
  obtain ⟨ρ,w,u,v⟩ := graph_point_of_presentation s p l a b
  have he := (graph_span s h c l).trans (graph_kernel s c w u v).symm
  let L := (LinearEquiv.ofInjective _ (graph_injective s h l a b)).trans
    (LinearEquiv.ofEq _ _ he)
  refine ⟨⟨ρ,w,u,v,L,fun t => ?_⟩⟩
  change s.φ (pair s h l (graph s h l) t) = _
  rw [pair_apply,graph_eq]
end

end
end EPI.FastChain.Descent
