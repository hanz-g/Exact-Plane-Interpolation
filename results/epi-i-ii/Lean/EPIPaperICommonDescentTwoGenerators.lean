import EPIPaperICommonDescentCompletedWeights

/-! I, §7.1. Two generators, the ideal description, flatness and exact specialization of all characters over the given disk. -/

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
/-! I, §7.1. Read divisibility by powers of a twisted coordinate as membership in a two-generator ideal of the original coarse ring. -/
variable (c : Cut r f)
include c

theorem first_split {a : A} (v : MvPowerSeries.X 0 ∣ s.φ a) :
    ∃ b z : A, a = x*b + r s.q.toPowerSeries*z := by
  have l : nodeBranch K 1 (f a) = 0 := by
    apply expand_injective s.nz
    rw [← s.axes,map_zero]
    obtain ⟨z,hz⟩ := v
    rw [hz,map_mul,first_zero,zero_mul]
  have i : axis K 0 ∣ f a := by
    obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective (f a)
    change specialize K t = _ at ht
    rw [← ht,nodeBranch_mk] at l
    rw [← ht,axis]
    exact map_dvd (specialize K) (X0_dvd_of_branch1_zero _ l)
  obtain ⟨b,hb⟩ := i
  obtain ⟨u,rfl⟩ := c.onto b
  have z : r PowerSeries.X ∣ a - x*u := (c.kernel _).mp (by
    rw [map_sub,map_mul,first_axis s,hb,sub_self])
  obtain ⟨w,hw⟩ := (parameter_ideal s).dvd_iff_dvd_left.mp z
  exact ⟨u,w,by rw [← hw];abel⟩

theorem first_span (hd : d ≤ m) {a : A} (v : MvPowerSeries.X 0 ^ d ∣ s.φ a) :
    ∃ b z : A, a = x*b + r s.q.toPowerSeries ^ d*z := by
  induction d generalizing a with
  | zero => exact ⟨0,a,by simp⟩
  | succ d ih =>
    obtain ⟨b,z,rfl⟩ := first_split s c ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans v)
    rw [map_add,map_mul,s.left,map_mul,s.uniformizer] at v
    have t := (dvd_add_right (dvd_mul_of_dvd_left
      (pow_dvd_pow (MvPowerSeries.X 0 : CompletedChart K) hd) (s.φ b))).mp v
    rw [pow_succ',parameter,mul_assoc,mul_dvd_mul_iff_left (axis_ne K)] at t
    obtain ⟨a,u,hu⟩ := ih (by omega) (opposite_dvd t)
    exact ⟨b+r s.q.toPowerSeries*a,u,by rw [hu,pow_succ];ring⟩
end

section
/-! I, §7.1. Two explicit generators for each total character and its precise coarse ideal. -/
include h in
theorem balance (nz : m ≠ 0) (l : j + d = m) : (ξ⁻¹)^d = ξ^j := by
  apply mul_right_cancel₀ (pow_ne_zero d (h.ne_zero nz))
  rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero d (h.ne_zero nz)),← pow_add,l,h.pow_eq_one]

def back (l : j + d = m) : weight s h j :=
  ⟨MvPowerSeries.X 1 ^ d, (mem_completeWeight _).mpr (by
    rw [map_pow,cyclic_X,smul_pow,show cyclicScalars ξ 1 = ξ⁻¹ from rfl,balance h s.nz l])⟩

theorem embed_front (l : j + d = m) : embed s h l (front s h j) = x := by
  apply s.inj
  rw [embed_apply,s.left]
  change MvPowerSeries.X 0 ^ d * MvPowerSeries.X 0 ^ j = _
  rw [← pow_add,add_comm d j,l]

theorem embed_back (l : j + d = m) :
    embed s h l (back s h l) = r s.q.toPowerSeries ^ d := by
  apply s.inj
  rw [embed_apply,map_pow,s.uniformizer,parameter,mul_pow]
  rfl

theorem generated (c : Cut r f) (l : j + d = m) (v : weight s h j) :
    ∃ a b : A, v = a • front s h j + b • back s h l := by
  obtain ⟨a,b,u⟩ := first_span s c (show d ≤ m by omega)
    (a:=embed s h l v) ⟨v.val,embed_apply s h l v⟩
  refine ⟨a,b,embed_injective s h l ?_⟩
  rw [map_add,map_smul,map_smul,embed_front,embed_back,u,smul_eq_mul,smul_eq_mul]
  ring

theorem pair_span (c : Cut r f) (l : j + d = m) (w : weight s h d) :
    LinearMap.range (pair s h l w) =
      Ideal.span {pair s h l w (front s h j),pair s h l w (back s h l)} := by
  ext a
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨b,z,rfl⟩ := generated s h c l v
    exact ⟨b,z,by rw [map_add,map_smul,map_smul];rfl⟩
  rintro ⟨b,z,rfl⟩
  exact ⟨b • front s h j + z • back s h l,by rw [map_add,map_smul,map_smul];rfl⟩

theorem image_ideal (c : Cut r f) (l : j + d = m) :
    LinearMap.range (embed s h l) = Ideal.span {x,r s.q.toPowerSeries ^ d} := by
  have t := pair_span s h c l (front s h d)
  change LinearMap.range (embed s h l) =
    Ideal.span {embed s h l (front s h j),embed s h l (back s h l)} at t
  rwa [embed_front,embed_back] at t
end

section
/-! I, §7.1. Exact semilinear specialization modulo the original uniformizer, independent of the choice of local root. -/
open scoped Pointwise

theorem reduce_onto (j : ℕ) : Function.Surjective (restrict s h j) := by
  intro u
  obtain ⟨z,hz⟩ := restrictWeight_surjective h s.nz j u
  exact ⟨⟨z.val,z.property⟩,hz⟩

theorem time_injective (a : PowerSeries K) (ha : a ≠ 0) (j : ℕ) :
    Function.Injective (fun z : weight s h j => r a • z) := by
  intro u v e
  have w := congrArg Subtype.val e
  change (r a • u).val = (r a • v).val at w
  rw [weight_action,weight_action,s.base] at w
  exact Subtype.ext (mul_left_cancel₀ ((map_ne_zero_iff _ (reparam_inj s.q)).mpr ha) w)

theorem reduce_iff (z : weight s h j) :
    restrict s h j z = 0 ↔ ∃ t : weight s h j, z = r s.q.toPowerSeries • t := by
  let a : completeWeight ξ j := ⟨z.val,z.property⟩
  change restrictWeight h s.nz j a = 0 ↔ _
  rw [← LinearMap.mem_ker,restrictWeight_kernel]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨⟨b.val,b.property⟩,Subtype.ext ?_⟩
    rw [weight_action,s.uniformizer]
    exact congrArg Subtype.val hb.symm
  rintro ⟨t,e⟩
  refine ⟨⟨t.val,t.property⟩,Subtype.ext ?_⟩
  change parameter K * t.val = z.val
  rw [e,weight_action,s.uniformizer]

theorem reduce_kernel (j : ℕ) :
    LinearMap.ker (restrict s h j) = r PowerSeries.X • (⊤ : Submodule A (weight s h j)) := by
  ext u
  rw [LinearMap.mem_ker,reduce_iff,Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top,true_and]
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨a,ha⟩ := (parameter_ideal s).dvd
    exact ⟨a • t,by rw [ha,mul_smul]⟩
  rintro ⟨t,rfl⟩
  obtain ⟨a,ha⟩ := (parameter_ideal s).symm.dvd
  exact ⟨a • t,by rw [ha,mul_smul]⟩

theorem flat_weight (j : ℕ) :
    let _ := Module.compHom (weight s h j) r
    Module.Flat (PowerSeries K) (weight s h j) := by
  intro
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout]
  apply Submodule.isTorsionFree_iff_torsion_eq_bot.mp
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro a v e
  by_cases ha : a = 0
  · exact Or.inl ha
  exact Or.inr (time_injective s h a ha j (e.trans (smul_zero (r a)).symm))
end

end
end EPI.FastChain.Descent
