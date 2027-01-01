import EPIPaperICommonCoarseTwistAndRamify
import EPIPaperICommonChainTwistedRegularity

/-! I, §7.5. The two independent tests for integral Laurent characters identify actual non-invariant sections of the same cyclic node. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. Extend the cyclic character test to fractions of branch functions. -/
open EPI.Incidence.Coble.TwistedNode Pole
variable {K : Type u} [Field K] {m : ℕ} {ξ : K}

theorem scale_inj (h : ξ ≠ 0) :
    Function.Injective (PowerSeries.rescale ξ : PowerSeries K →+* PowerSeries K) := by
  have l : Function.LeftInverse (PowerSeries.rescale ξ⁻¹) (PowerSeries.rescale ξ) := by
    intro x
    change ((PowerSeries.rescale ξ⁻¹).comp (PowerSeries.rescale ξ)) x = x
    rw [← PowerSeries.rescale_mul,mul_inv_cancel₀ h,PowerSeries.rescale_one]
    rfl
  exact l.injective

def rotate (h : ξ ≠ 0) : LaurentSeries K →+* LaurentSeries K :=
  IsFractionRing.lift (g := (seriesIn K).comp (PowerSeries.rescale ξ))
    ((seriesIn_injective K).comp (scale_inj h))

theorem rotate_series (h : ξ ≠ 0) (x : PowerSeries K) :
    rotate h (seriesIn K x) = seriesIn K (PowerSeries.rescale ξ x) :=
  IsFractionRing.lift_algebraMap (g := (seriesIn K).comp (PowerSeries.rescale ξ))
    ((seriesIn_injective K).comp (scale_inj h)) x

abbrev lc (K : Type u) [Field K] : K →+* LaurentSeries K :=
  (seriesIn K).comp PowerSeries.C

theorem rotate_X (h : ξ ≠ 0) :
    rotate h (seriesIn K PowerSeries.X) = lc K ξ * seriesIn K PowerSeries.X := by
  rw [rotate_series,PowerSeries.rescale_X,map_mul]; rfl
end

section
/-! I, §7.5. Every rational function from the coarse Laurent field is fixed on both branches. -/
open EPI.Incidence.Coble.TwistedNode Pole
variable {K : Type u} [Field K] {m : ℕ} {ξ : K}

theorem scale_expand (v : ξ ^ m = 1) (hm : m ≠ 0) (x : PowerSeries K) :
    PowerSeries.rescale ξ (PowerSeries.expand m hm x) = PowerSeries.expand m hm x := by
  ext n
  rw [PowerSeries.coeff_rescale]
  by_cases e : m ∣ n
  · obtain ⟨k,rfl⟩ := e
    simp [pow_mul,v]
  rw [PowerSeries.coeff_expand_of_not_dvd m hm x e,mul_zero]

theorem rotate_ramify (h : ξ ≠ 0) (v : ξ ^ m = 1) (hm : m ≠ 0) (x : LaurentSeries K) :
    rotate h (ramify K hm x) = ramify K hm x := by
  obtain ⟨a,b,_,e⟩ := IsFractionRing.div_surjective (PowerSeries K) x
  have q (y : PowerSeries K) : rotate h (ramify K hm (seriesIn K y)) =
      ramify K hm (seriesIn K y) := by
    rw [ramify_series,rotate_series,scale_expand v]
  rw [← e,map_div₀,map_div₀,q a,q b]

theorem cycle_ne (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (b : Fin 2) :
    cyclicScalars ξ b ≠ 0 := by
  have n := h.ne_zero hm
  fin_cases b
  · exact n
  exact inv_ne_zero n

theorem cycle_pow (h : IsPrimitiveRoot ξ m) (b : Fin 2) :
    cyclicScalars ξ b ^ m = 1 := by
  fin_cases b
  · exact h.pow_eq_one
  change ξ⁻¹ ^ m = 1
  rw [inv_pow,h.pow_eq_one,inv_one]
end

section
/-! I, §7.5. The power series character test inside the ramified Laurent field. -/
open EPI.Incidence.Coble.TwistedNode Pole
variable {K : Type u} [Field K] {m : ℕ} {ξ : K}
open PowerSeries
variable {r : ℕ} (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0)

/-- The Laurent and power series character tests agree on integral
elements. -/
theorem rotate_iff (b : Fin 2) (x : PowerSeries K) :
    rotate (cycle_ne h hm b) (seriesIn K x) = lc K (ξ ^ r) * seriesIn K x ↔
    rescale (cyclicScalars ξ b) x = ξ ^ r • x := by
  rw [rotate_series,show lc K (ξ ^ r) = seriesIn K (C (ξ ^ r)) from rfl,← map_mul,
    (seriesIn_injective K).eq_iff]
  rw [Algebra.smul_def]; rfl

theorem rotate_weight (b : Fin 2) (y : weightSpace h hm r) :
    rotate (cycle_ne h hm b) (seriesIn K (nodeBranch K b y.val)) =
      lc K (ξ ^ r) * seriesIn K (nodeBranch K b y.val) := by
  rw [rotate_iff h hm,← branch_action h hm b,(mem_weightSpace h hm _).mp y.property,_root_.map_smul]

theorem rotate_power (b : Fin 2) (z : ℤ) :
    rotate (cycle_ne h hm b) (seriesIn K PowerSeries.X ^ z) =
      lc K (cyclicScalars ξ b ^ z) * seriesIn K PowerSeries.X ^ z := by
  rw [map_zpow₀,rotate_X,mul_zpow,map_zpow₀]
end

section
/-! I, §7.5. Detect the vanishing constant term of each non-invariant axis by its Laurent character. -/
open EPI.Incidence.Coble.TwistedNode Pole
variable {K : Type u} [Field K] {m : ℕ} {ξ : K}
open PowerSeries
variable {r : ℕ} (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0)

def AxisValue (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (r : ℕ) (b : Fin 2) (z : LaurentSeries K) :
    Prop := (∃ a, seriesIn K a = z) ∧ rotate (cycle_ne h hm b) z = lc K (ξ ^ r) * z

theorem AxisValue.of_weight (b : Fin 2) (y : weightSpace h hm r) :
    AxisValue h hm r b (seriesIn K (nodeBranch K b y.val)) :=
  ⟨⟨_,rfl⟩,rotate_weight h hm b y⟩

theorem character_zero {f : PowerSeries K} {b : Fin 2} (hr : r < m) (n : r ≠ 0)
    (a : AxisValue h hm r b (seriesIn K f)) : f.constantCoeff = 0 := by
  have q := (rotate_iff h hm b f).mp a.2
  have z := congrArg (PowerSeries.coeff 0) q
  rw [PowerSeries.coeff_rescale,pow_zero,one_mul,_root_.map_smul,
    PowerSeries.coeff_zero_eq_constantCoeff,smul_eq_mul] at z
  by_contra e
  exact (h.pow_ne_one_of_pos_of_lt n hr)
    (mul_right_cancel₀ e (z.symm.trans (one_mul _).symm))
end

section
/-! I, §7.5. Two integral Laurent characters of the same nonzero weight determine a genuine closed-node vector. -/
open EPI.Incidence.Coble.TwistedNode Pole
variable {K : Type u} [Field K] {m : ℕ} {ξ : K}
open PowerSeries
variable {r : ℕ} (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0)

/-- A non-invariant position imposes no common-value equation.
Test both branches independently and recover an actual weight vector. -/
theorem pair_axis (hr : r < m) (n : r ≠ 0) (z : Fin 2 → LaurentSeries K)
    (a : ∀ b, AxisValue h hm r b (z b)) :
    ∃ y : weightSpace h hm r, ∀ b, seriesIn K (nodeBranch K b y.val) = z b := by
  obtain ⟨f,hf⟩ := (a 0).1
  obtain ⟨g,hg⟩ := (a 1).1
  have l : AxisValue h hm r 0 (seriesIn K f) := hf.symm ▸ a 0
  have t : AxisValue h hm r 1 (seriesIn K g) := hg.symm ▸ a 1
  obtain ⟨y,i,j⟩ := (node_pair_image f g).mpr
    ((character_zero h hm hr n l).trans (character_zero h hm hr n t).symm)
  have e : y ∈ weightSpace h hm r := by
    rw [weight_branches,i,j]
    exact ⟨(rotate_iff h hm _ _).mp l.2,(rotate_iff h hm _ _).mp t.2⟩
  refine ⟨⟨y,e⟩,fun b => ?_⟩
  change seriesIn K (nodeBranch K b y) = z b
  fin_cases b
  · exact (congrArg (seriesIn K) i).trans hf
  exact (congrArg (seriesIn K) j).trans hg
end

end
end EPI.FastChain.Coarse
