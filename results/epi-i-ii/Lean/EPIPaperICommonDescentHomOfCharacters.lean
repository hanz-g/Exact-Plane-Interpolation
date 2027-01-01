import EPIPaperICommonDescentTwoGenerators
import EPIPaperICommonDescentIndependentCharacters

/-! I, §7.5. Internal Hom on the coarse chart is exactly the difference character. The identities for evaluation, duality and product keep the actual multipliers. -/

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
/-! I, §7.5. All maps between the actual character modules come from regular multipliers upstairs. -/
variable {k l : ℕ}

theorem opposite_power {a : CompletedChart K}
    (v : MvPowerSeries.X 0 ^ j ∣ MvPowerSeries.X 1 ^ l * a) :
    MvPowerSeries.X 0 ^ j ∣ a := by
  induction l with
  | zero => simpa only [pow_zero,one_mul] using v
  | succ l ih =>
    rw [pow_succ',mul_assoc] at v
    exact ih (opposite_dvd v)

/-- Every coarse-linear map between two characters satisfies the
multiplication identity, including on the nonfree locus. -/
theorem cross (hj : j ≤ m) (T : weight s h j →ₗ[A] weight s h d)
    (a b : weight s h j) : a.val * (T b).val = b.val * (T a).val := by
  let c := embed s h (Nat.add_sub_of_le hj)
  have e : c a • b = c b • a := by
    apply Subtype.ext
    rw [weight_action,weight_action]
    unfold c
    rw [embed_apply,embed_apply,mul_assoc,mul_assoc,mul_comm a.val]
  have w := congrArg T e
  rw [map_smul,map_smul] at w
  have z := congrArg Subtype.val w
  rw [weight_action,weight_action] at z
  unfold c at z
  rw [embed_apply,embed_apply,mul_assoc,mul_assoc] at z
  exact mul_left_cancel₀ (pow_ne_zero _ (axis_ne K)) z

theorem multiplier (hj : j ≤ m) (T : weight s h j →ₗ[A] weight s h d) :
    ∃ z : CompletedChart K, ∀ a, (T a).val = z * a.val := by
  let p := front s h j
  have f := cross s h hj T p (back s h (Nat.add_sub_of_le hj))
  have v : MvPowerSeries.X 0 ^ j ∣ MvPowerSeries.X 1 ^ (m-j) * (T p).val :=
    ⟨_,f.symm⟩
  obtain ⟨z,e⟩ := opposite_power v
  refine ⟨z,fun a => mul_left_cancel₀ (pow_ne_zero j (axis_ne K)) ?_⟩
  exact (cross s h hj T p a).trans (by rw [e];ring)
end

section
/-! I, §7.5. Read off the character of a multiplier, and multiply with any prescribed compatible character. -/
variable {k l : ℕ} (c : ξ^k * ξ^j = ξ^d)

include c in
theorem multiplier_weight (T : weight s h j →ₗ[A] weight s h d)
    {z : CompletedChart K} (w : ∀ a, (T a).val = z * a.val) :
    z ∈ weight s h k := by
  let a := front s h j
  have e := weight_eq s h (T a)
  rw [w,map_mul,weight_eq,← c, mul_smul,mul_smul_comm] at e
  have b : a.val ≠ 0 := pow_ne_zero _ (axis_ne K)
  apply (mem_completeWeight _).mpr
  apply mul_right_cancel₀ b
  apply smul_right_injective (CompletedChart K) (pow_ne_zero j (h.ne_zero s.nz))
  rw [smul_comm (ξ^k) (ξ^j)] at e
  rw [smul_mul_assoc]
  exact e

/-- Multiplication with the difference character on the regular cover. -/
def multiply (c : ξ^k * ξ^j = ξ^d) :
    weight s h k →ₗ[A] weight s h j →ₗ[A] weight s h d where
  toFun z :=
    { toFun := fun a => ⟨z.val*a.val,(mem_completeWeight _).mpr (by
        rw [map_mul,weight_eq,weight_eq,smul_mul_assoc,mul_smul_comm,smul_smul,c])⟩
      map_add' := fun a b => Subtype.ext (mul_add z.val a.val b.val)
      map_smul' := fun r a => Subtype.ext (mul_left_comm z.val (s.φ r) a.val) }
  map_add' z w := LinearMap.ext fun a => Subtype.ext (add_mul z.val w.val a.val)
  map_smul' r z := LinearMap.ext fun a => Subtype.ext (mul_assoc (s.φ r) z.val a.val)

theorem multiply_val (z : weight s h k) (a : weight s h j) :
    (multiply s h c z a).val = z.val * a.val := rfl
end

section
/-! I, §7.5. An isomorphism with all coarse module morphisms, including their evaluation maps. -/
variable {k l : ℕ} (c : ξ^k * ξ^j = ξ^d)

theorem multiply_bijective (hj : j ≤ m) : Function.Bijective (multiply s h c) := by
  constructor
  · intro a b e
    have w := congrArg (fun T : weight s h j →ₗ[A] weight s h d => (T (front s h j)).val) e
    exact Subtype.ext (mul_right_cancel₀ (pow_ne_zero j (axis_ne K)) w)
  intro T
  obtain ⟨z,w⟩ := multiplier s h hj T
  exact ⟨⟨z,multiplier_weight s h c T w⟩,LinearMap.ext fun a => Subtype.ext (w a).symm⟩

/-- The full internal Hom is a single difference character.
The isomorphism acts by actual multiplication on power series. -/
def homWeight (hj : j ≤ m) :
    weight s h k ≃ₗ[A] (weight s h j →ₗ[A] weight s h d) :=
  LinearEquiv.ofBijective _ (multiply_bijective s h c hj)

theorem homWeight_apply (hj : j ≤ m) (a : weight s h k) (b : weight s h j) :
    (homWeight s h c hj a b).val = a.val * b.val := rfl

theorem homWeight_symm (hj : j ≤ m)
    (T : weight s h j →ₗ[A] weight s h d) (b : weight s h j) :
    ((homWeight s h c hj).symm T).val * b.val = (T b).val := by
  rw [← homWeight_apply s h c hj,LinearEquiv.apply_symm_apply]
end

section
/-! I, §7.5. Differences of arbitrary signed characters, with their canonical representatives. -/
variable {a b c : ℤ}

/-- The least nonnegative exponent of an integral character. -/
def residue (m : ℕ) (a : ℤ) : ℕ := (a % (m:ℤ)).toNat

theorem residue_lt (hm : m ≠ 0) (a : ℤ) : residue m a < m := by
  have ht : 0 < (m:ℤ) := by omega
  have e := Int.emod_lt_of_pos a ht
  unfold residue
  omega

theorem residue_nat (hj : j < m) : residue m j = j := by
  rw [residue,Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]

include h in
theorem residue_value (hm : m ≠ 0) (a : ℤ) : ξ ^ residue m a = ξ ^ a := by
  have e : (residue m a : ℤ) = a % (m:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  conv_rhs => rw [← Int.emod_add_mul_ediv a m]
  rw [zpow_add₀ (h.ne_zero hm),zpow_mul,zpow_natCast,h.pow_eq_one,one_zpow,mul_one,
    ← e,zpow_natCast]

abbrev eig (a : ℤ) := weight s h (residue m a)

theorem eig_eq (z : eig s h a) : cyclicAction ξ z.val = ξ^a • z.val := by
  rw [← residue_value h s.nz]
  exact weight_eq s h z

theorem to_eig {z : CompletedChart K} (v : cyclicAction ξ z = ξ^a • z) :
    z ∈ eig s h a := by
  apply (mem_completeWeight _).mpr
  rw [residue_value h s.nz]
  exact v

def times (a b : ℤ) : eig s h a ≃ₗ[A] (eig s h b →ₗ[A] eig s h (a+b)) :=
  homWeight s h (by
    rw [residue_value h s.nz,residue_value h s.nz,residue_value h s.nz,
      zpow_add₀ (h.ne_zero s.nz)]) (residue_lt s.nz b).le

def divide (a b : ℤ) : eig s h (b-a) ≃ₗ[A] (eig s h a →ₗ[A] eig s h b) :=
  homWeight s h (by
    rw [residue_value h s.nz,residue_value h s.nz,residue_value h s.nz,
      ← zpow_add₀ (h.ne_zero s.nz),sub_add_cancel]) (residue_lt s.nz a).le
end

section
/-! I, §7.5. Read out Hom between any two modules with given character frames. -/
variable {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module A M] [Module A N] [Module A P] {a b c : ℤ}

/-- A chart records the coefficients of the *invariant sections* in
the regular frame. Their character is opposite to the frame character. -/
abbrev Coordinates (M : Type u) [AddCommGroup M] [Module A M] (a : ℤ) :=
  M ≃ₗ[A] eig s h a

def zeroCoordinates : Coordinates s h A 0 :=
  (LinearEquiv.ofBijective _ (invariant_bijective s h)).trans
    (LinearEquiv.ofEq _ _ (by rw [eig,residue,Int.zero_emod,Int.toNat_zero]))

theorem zeroCoordinates_val (z : A) : (zeroCoordinates s h z).val = s.φ z := rfl

def homCoordinates (e : Coordinates s h M a) (g : Coordinates s h N b) :
    Coordinates s h (M →ₗ[A] N) (b-a) :=
  (LinearEquiv.arrowCongr e g).trans (divide s h a b).symm

theorem homCoordinates_val (e : Coordinates s h M a) (g : Coordinates s h N b)
    (T : M →ₗ[A] N) (v : M) :
    (homCoordinates s h e g T).val * (e v).val = (g (T v)).val := by
  let l : eig s h a →ₗ[A] eig s h b := LinearEquiv.arrowCongr e g T
  change ((divide s h a b).symm l).val * (e v).val = _
  have t : ∀ (u : eig s h (b-a)) (z : eig s h a),
      u.val*z.val = (divide s h a b u z).val := fun _ _ => rfl
  rw [t,LinearEquiv.apply_symm_apply]
  change (g (T (e.symm (e v)))).val = _
  rw [LinearEquiv.symm_apply_apply]
end

section
/-! I, §7.5. Dual and reflexive product of characters by internal Hom. -/
variable {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module A M] [Module A N] [Module A P] {a b c : ℤ}

def reindex (v : a = b) (e : Coordinates s h M a) : Coordinates s h M b :=
  e.trans (LinearEquiv.ofEq _ _ (congrArg (eig s h) v))

theorem reindex_val (v : a = b) (e : Coordinates s h M a) (z : M) :
    (reindex s h v e z).val = (e z).val := rfl

theorem nonzero_coefficient (e : Coordinates s h M a) :
    ∃ v : M, (e v).val ≠ 0 := by
  let z := front s h (residue m a)
  refine ⟨e.symm z,?_⟩
  rw [LinearEquiv.apply_symm_apply]
  exact pow_ne_zero _ (axis_ne K)

def dualCoordinates (e : Coordinates s h M a) : Coordinates s h (Module.Dual A M) (-a) :=
  reindex s h (zero_sub a) (homCoordinates s h e (zeroCoordinates s h))

theorem dualCoordinates_val (e : Coordinates s h M a) (T : Module.Dual A M) (v : M) :
    (dualCoordinates s h e T).val * (e v).val = s.φ (T v) :=
  homCoordinates_val s h e (zeroCoordinates s h) T v

def productCoordinates (e : Coordinates s h M a) (g : Coordinates s h N b) :
    Coordinates s h (Module.Dual A M →ₗ[A] N) (a+b) :=
  reindex s h (show b - -a = a+b by abel) (homCoordinates s h (dualCoordinates s h e) g)

theorem productCoordinates_val (e : Coordinates s h M a) (g : Coordinates s h N b)
    (T : Module.Dual A M →ₗ[A] N) (l : Module.Dual A M) :
    (productCoordinates s h e g T).val * (dualCoordinates s h e l).val = (g (T l)).val :=
  homCoordinates_val s h (dualCoordinates s h e) g T l
end

section
/-! I, §7.5. Biduality on completed characters and the exact embedding of pure tensors. -/
variable {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module A M] [Module A N] [Module A P] {a b c : ℤ}

theorem bidual_val (e : Coordinates s h M a) (v : M) :
    (dualCoordinates s h (dualCoordinates s h e) (Module.Dual.eval A M v)).val = (e v).val := by
  obtain ⟨l,t⟩ := nonzero_coefficient s h (dualCoordinates s h e)
  apply mul_right_cancel₀ t
  rw [dualCoordinates_val,Module.Dual.eval_apply,← dualCoordinates_val s h e l v,mul_comm]

theorem reflexive (e : Coordinates s h M a) : Function.Bijective (Module.Dual.eval A M) := by
  let d := reindex s h (neg_neg a) (dualCoordinates s h (dualCoordinates s h e))
  have u : Module.Dual.eval A M = (e.trans d.symm).toLinearMap := by
    ext v : 1
    change Module.Dual.eval A M v = d.symm (e v)
    exact d.eq_symm_apply.mpr (Subtype.ext (bidual_val s h e v))
  rw [u]
  exact (e.trans d.symm).bijective

def pure (v : M) (w : N) : Module.Dual A M →ₗ[A] N :=
  (Module.Dual.eval A M v).smulRight w

theorem pure_val (e : Coordinates s h M a) (g : Coordinates s h N b)
    (v : M) (w : N) :
    (productCoordinates s h e g (pure v w)).val = (e v).val * (g w).val := by
  obtain ⟨l,t⟩ := nonzero_coefficient s h (dualCoordinates s h e)
  apply mul_right_cancel₀ t
  rw [productCoordinates_val]
  change (g (l v • w)).val = _
  rw [map_smul,weight_action,← dualCoordinates_val s h e l v,mul_assoc,mul_comm]
end

end
end EPI.FastChain.Descent
