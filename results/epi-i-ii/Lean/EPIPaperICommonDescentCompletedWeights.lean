import EPIPaperICommonPlumbingInvariantStalk
import EPIPaperICommonNodeTotalFrame

/-! I, §7.1. Characters on the total regular chart give finite modules over the completed coarse stalk. Pair complementary weights by multiplication. -/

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
/-! I, §7.1. The eigenspace of the regular chart is a module over the actual completed local ring with its own semilinear reduction. -/
include h in
theorem fixed (a : A) : cyclicAction ξ (s.φ a) = s.φ a :=
  (s.image h _).mp ⟨a,rfl⟩

/-- The actual coarse local ring acts on every total character module. -/
def weight (h : IsPrimitiveRoot ξ m) (j : ℕ) : let _ := s.φ.toAlgebra
    Submodule A (CompletedChart K) :=
  let _ := s.φ.toAlgebra
  { carrier := (completeWeight ξ j : Set (CompletedChart K))
    add_mem' := (completeWeight ξ j).add_mem
    zero_mem' := (completeWeight ξ j).zero_mem
    smul_mem' := by
      intro a v hv
      change s.φ a * v ∈ completeWeight ξ j
      rw [mem_completeWeight,map_mul,fixed s h,(mem_completeWeight _).mp hv,mul_smul_comm] }

theorem weight_action (a : A) (v : weight s h j) :
    (a • v).val = s.φ a * v.val := rfl

theorem weight_eq (v : weight s h j) : cyclicAction ξ v.val = ξ^j • v.val :=
  (mem_completeWeight _).mp v.property

def restrict (j : ℕ) : weight s h j →ₛₗ[f] weightSpace h s.nz j where
  toFun v := ⟨specialize K v.val,specialize_mem h s.nz (weight_eq s h v)⟩
  map_add' v w := Subtype.ext (map_add _ v.val w.val)
  map_smul' a v := Subtype.ext (by
    change specialize K (s.φ a * v.val) = nodeCover K s.nz (f a) * specialize K v.val
    rw [map_mul,s.cut])
end

section
/-! I, §7.1. Pair opposite characters and embed each module into the coarse stalk. -/
include h in
theorem invariant_product (l : j + d = m)
    {a b : CompletedChart K} (u : cyclicAction ξ a = ξ^d • a)
    (v : cyclicAction ξ b = ξ^j • b) : ∃ c, s.φ c = a*b := by
  apply (s.image h _).mpr
  rw [map_mul,u,v,smul_mul_assoc,mul_smul_comm,smul_smul,← pow_add,add_comm d j,l,
    h.pow_eq_one,one_smul]

theorem axis_weight (j : ℕ) (ξ : K) :
    cyclicAction ξ (MvPowerSeries.X 0 ^ j) = ξ^j • MvPowerSeries.X 0 ^ j := by
  rw [map_pow,cyclic_X,smul_pow]
  rfl

theorem axis_ne (K : Type u) [Field K] :
    (MvPowerSeries.X (0 : Fin 2) : CompletedChart K) ≠ 0 := by
  intro e
  exact parameter_regular K (by rw [parameter,e,zero_mul])

def front (j : ℕ) : weight s h j :=
  ⟨_, (mem_completeWeight _).mpr (axis_weight j ξ)⟩

theorem paired (l : j + d = m) (w : weight s h d) (v : weight s h j) :
    ∃ c, s.φ c = w.val * v.val :=
  invariant_product s h l (weight_eq s h w) (weight_eq s h v)

/-- Multiplication of complementary characters on the coarse stalk. -/
def pair (l : j + d = m) (w : weight s h d) : weight s h j →ₗ[A] A where
  toFun v := (paired s h l w v).choose
  map_add' v z := by
    apply s.inj
    rw [map_add,(paired s h l w v).choose_spec,(paired s h l w z).choose_spec,
      (paired s h l w (v+z)).choose_spec,Submodule.coe_add,mul_add]
  map_smul' a v := by
    apply s.inj
    change _ = s.φ (a * _)
    rw [map_mul,(paired s h l w v).choose_spec,(paired s h l w (a • v)).choose_spec,
      weight_action,mul_left_comm]

theorem pair_apply (l : j + d = m) (w : weight s h d) (v : weight s h j) :
    s.φ (pair s h l w v) = w.val * v.val := (paired s h l w v).choose_spec

theorem pair_inj (l : j + d = m) {w : weight s h d} (a : w.val ≠ 0) :
    Function.Injective (pair s h l w) := by
  intro u v e
  have z := congrArg s.φ e
  rw [pair_apply,pair_apply] at z
  exact Subtype.ext (mul_left_cancel₀ a z)

/-- Complementary pure powers embed characters in the coarse ring. -/
def embed (l : j + d = m) := pair s h l (front s h d)

theorem embed_apply (l : j + d = m) (v : weight s h j) :
    s.φ (embed s h l v) = MvPowerSeries.X 0 ^ d * v.val := pair_apply s h l _ v

theorem embed_injective (l : j + d = m) : Function.Injective (embed s h l) :=
  pair_inj s h l (w:=front s h d) (pow_ne_zero _ (axis_ne K))

theorem finite_weight [IsNoetherianRing A] (hj : j < m) :
    Module.Finite A (weight s h j) :=
  Module.Finite.of_injective _ (embed_injective s h (Nat.add_sub_of_le hj.le))
end

section
/-! I, §7.1. Normalize the smoothing parameter and cancel the opposite coordinate by its branch restriction. -/
include s in
theorem first_axis : f x = axis K 0 := by
  apply nodeCover_injective s.nz
  rw [← s.cut,s.left,axis,nodeCover_mk,MvPowerSeries.expand_X]

include s in
theorem second_axis : f y = axis K 1 := by
  apply nodeCover_injective s.nz
  rw [← s.cut,s.right,axis,nodeCover_mk,MvPowerSeries.expand_X]

theorem parameter_ideal :
    Associated (r PowerSeries.X) (r s.q.toPowerSeries) :=
  (show Associated PowerSeries.X s.q.toPowerSeries from
    ⟨s.q.isUnit_mk_coeff_succ.unit,s.q.toPowerSeries_eq_X_mul.symm⟩).map r

theorem first_zero (K : Type u) [Field K] :
    branch K 1 (MvPowerSeries.X 0) = 0 := other_axis one_ne_zero

theorem second_read (K : Type u) [Field K] :
    branch K 1 (MvPowerSeries.X 1) = PowerSeries.X := same_axis 1

theorem opposite_dvd {a : CompletedChart K}
    (v : MvPowerSeries.X 0 ^ d ∣ MvPowerSeries.X 1 * a) :
    MvPowerSeries.X 0 ^ d ∣ a := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    rw [pow_succ'] at v
    have e := dvd_of_mul_right_dvd v
    obtain ⟨z,hz⟩ := e
    have u := congrArg (branch K 1) hz
    rw [map_mul,second_read,map_mul,first_zero,zero_mul] at u
    obtain ⟨b,rfl⟩ := X0_dvd_of_branch1_zero a ((mul_eq_zero.mp u).resolve_left PowerSeries.X_ne_zero)
    rw [mul_left_comm, mul_dvd_mul_iff_left (axis_ne K)] at v
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih v)
end

end
end EPI.FastChain.Descent
