import EPIPaperICommonThicknessOrderedWalk

/-! I, §7.1. A chain with n internal components has thickness n+1 and coordinate orders i, n+1−i. -/

namespace EPI.FastChain.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {E X Y : Scheme.{u}}

section
/-! I, §7.1. The bounded orders obey the forward estimate. The opposite simple zero gives a lower bound on every step. -/
variable [AlgebraicGeometry.IsIntegral E] [E.Over (Spec (.of K))]
    {y : Y} {c : X ⟶ Y} {t : Y.presheaf.stalk y} {n : ℕ}
variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian E]
    [IsProper (E ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (E ↘ Spec (.of K))]

namespace Walk
variable (d : Walk K E c t n) {g h : Y.presheaf.stalk y}
    {s : PowerSeries K →+* Y.presheaf.stalk y} {z : PowerSeries K}

theorem concave (g : Y.presheaf.stalk y) (i : ℕ) (hi : i+1 < n) :
    d.height g i + d.height g (i+2) ≤ 2 * d.height g (i+1) := by
  by_cases b : d.height g (i+1) ≤ n
  · have := d.closed
    exact (d.inside (i+1) (by omega) hi.le).concavity
      (d.joint i (by omega)).reverse (d.joint (i+1) hi.le) (d.right i (by omega))
      (d.left (i+1) hi.le) (d.lower g (i+1) (by omega) hi.le)
      (d.next g (i+1) (by omega) hi.le b) (d.from_left g i (by omega)) (d.from_right g _ hi)
  have L := d.cap g i
  have R := d.cap g (i+2)
  omega

theorem upper (lin : (d.joint 0 (Nat.zero_le n)).read g ∉ maximalIdeal _ ^ 2) :
    ∀ i ≤ n, d.height g i ≤ i :=
  rising_bound (d.start g) (d.initial g lin) (d.concave g)

theorem terminal (time : s PowerSeries.X = t) (hh : h ∈ maximalIdeal _)
    (lin : (d.joint n le_rfl).read h ∉ maximalIdeal _ ^ 2)
    (approx : g*h - s z ∈ maximalIdeal _ ^ (n+2))
    (u : d.height g n ≤ n) :
    d.height g (n-1) < d.height g n ∧
      ∃ w, IsUnit w ∧ z = PowerSeries.X^(d.height g n+1) * w := by
  have pos := d.pos
  cases n with
  | zero => omega
  | succ i =>
    have := d.closed
    exact (d.inside (i+1) pos le_rfl).last_step (d.joint i (by omega)).reverse
      (d.joint (i+1) le_rfl) (d.right i (by omega)) (d.left (i+1) le_rfl)
      (d.lower g (i+1) pos le_rfl) (d.next g (i+1) pos le_rfl u)
      (d.from_left g i (by omega)) time hh lin (Ideal.pow_le_pow_right (by omega) approx)

end Walk
end

section
/-! I, §7.1. Derive the thickness and the precise order profile from a chain of ordinary crossings. -/
variable [AlgebraicGeometry.IsIntegral E] [E.Over (Spec (.of K))]
    {y : Y} {c : X ⟶ Y} {t : Y.presheaf.stalk y} {n : ℕ}
variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian E]
    [IsProper (E ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (E ↘ Spec (.of K))]
variable {g h : Y.presheaf.stalk y}
    {s : PowerSeries K →+* Y.presheaf.stalk y} {z : PowerSeries K}

/-- The chain has n+1 edges. The argument uses only n+2 jets of the
product and the first jet at either end. The powers on internal components
are conclusions, not data supplied with the model. -/
theorem Walk.thickness (d : Walk K E c t n) (time : s PowerSeries.X = t)
    (hh : h ∈ maximalIdeal _)
    (start : (d.joint 0 (Nat.zero_le n)).read g ∉ maximalIdeal _ ^ 2)
    (finish : (d.joint n le_rfl).read h ∉ maximalIdeal _ ^ 2)
    (approx : g*h - s z ∈ maximalIdeal _ ^ (n+2)) :
    (∃ w, IsUnit w ∧ z = PowerSeries.X^(n+1) * w) ∧
    ∀ i, ∀ l : 0 < i, ∀ r : i ≤ n, (d.inside i l r).Divides g i ∧
      ¬ (d.inside i l r).Divides g (i+1) := by
  obtain ⟨up,e⟩ := d.terminal time hh finish approx (d.upper start n le_rfl)
  have a := rising_exact (d.start g) (d.initial g start) (d.concave g) up
  rw [a _ le_rfl] at e
  refine ⟨e,fun i l r => ?_⟩
  have v := d.lower g i l r
  have w := d.next g i l r ((d.upper start i r).trans r)
  rw [a i r] at v w
  exact ⟨v,w⟩
end

section
/-! I, §7.1. The same approximations determine the order of the second coordinate on every component. -/
variable [AlgebraicGeometry.IsIntegral E] [E.Over (Spec (.of K))]
    {y : Y} {c : X ⟶ Y} {t : Y.presheaf.stalk y} {n : ℕ}
variable [AlgebraicGeometry.IsIntegral X]
variable {j : E ⟶ X} {g h : Y.presheaf.stalk y} {i : ℕ}

namespace Internal
variable (d : Internal j c t)

omit [AlgebraicGeometry.IsIntegral X] in
theorem high {a : Y.presheaf.stalk y} (h : a ∈ maximalIdeal _ ^ n) : d.Divides a n := by
  have v : (maximalIdeal (Y.presheaf.stalk y)).map d.generic ≤
      Ideal.span {d.generic t} := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro w hw
    change d.generic w ∈ Ideal.span {fromPoint c _ (d.image (genericPoint E)) t}
    rw [← d.reduced]
    exact d.downstairs w hw
  rw [Divides,← Ideal.mem_span_singleton,← Ideal.span_singleton_pow]
  apply Ideal.pow_right_mono v
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

theorem complementary (e : i ≤ n) (h₁ : d.Divides g i) (h₂ : ¬ d.Divides g (i+1))
    {v : Y.presheaf.stalk y} (hv : IsUnit v)
    (w : g*h - t^n * v ∈ maximalIdeal _ ^ (n+1)) :
    d.Divides h (n-i) ∧ ¬ d.Divides h (n-i+1) := by
  obtain ⟨u,a,hu⟩ := d.leading h₁ h₂
  have iu := isUnit_of_map_unit (residue j) _ (isUnit_iff_ne_zero.mpr hu)
  obtain ⟨q,b⟩ := d.high w
  rw [map_sub,map_mul,map_mul,map_pow,a,sub_eq_iff_eq_add,pow_succ,
    mul_assoc (_^n),← mul_add,mul_assoc,show d.generic t ^ n = d.generic t ^ i * d.generic t ^ (n-i) by rw [← pow_add,Nat.add_sub_of_le e],mul_assoc] at b
  have eq := mul_left_cancel₀ (pow_ne_zero i d.regular) b
  have nz : residue j (d.generic t) = 0 := by
    rw [← RingHom.mem_ker,d.reduced]
    exact Ideal.mem_span_singleton_self _
  have unit : IsUnit (d.generic t * q + d.generic v) := by
    apply isUnit_of_map_unit (residue j)
    rw [map_add,map_mul,nz,zero_mul,zero_add]
    exact (hv.map d.generic).map _
  rw [Divides,Divides,← iu.dvd_mul_left (a:=d.generic t ^ (n-i)),← iu.dvd_mul_left (a:=d.generic t ^ (n-i+1))]
  rw [eq,unit.dvd_mul_right,unit.dvd_mul_right,pow_succ]
  refine ⟨dvd_rfl,fun hd => ?_⟩
  obtain ⟨k,hk⟩ := hd
  rw [mul_assoc] at hk
  have h₀ := mul_left_cancel₀ (pow_ne_zero _ d.regular) ((mul_one _).trans hk)
  have h₃ := congrArg (residue j) h₀
  rw [map_one,map_mul,nz,zero_mul] at h₃
  exact one_ne_zero h₃

end Internal
end

section
/-! I, §7.1. Both orders are outputs of the same finite-jet calculation. -/
variable [AlgebraicGeometry.IsIntegral E] [E.Over (Spec (.of K))]
    {y : Y} {c : X ⟶ Y} {t : Y.presheaf.stalk y} {n : ℕ}
variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian E]
    [IsProper (E ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (E ↘ Spec (.of K))]
variable {g h : Y.presheaf.stalk y}
    {s : PowerSeries K →+* Y.presheaf.stalk y} {z : PowerSeries K}

/-- Both coordinates along every internal component, with precisely the
orientation of the two given branches. -/
def Walk.Profile (d : Walk K E c t n) (g h : Y.presheaf.stalk y) : Prop :=
  ∀ i, ∀ l : 0 < i, ∀ r : i ≤ n,
    let a := d.inside i l r
    a.Divides g i ∧ ¬ a.Divides g (i+1) ∧
      a.Divides h (n+1-i) ∧ ¬ a.Divides h (n+1-i+1)

theorem Walk.profile (d : Walk K E c t n) (time : s PowerSeries.X = t)
    (hh : h ∈ maximalIdeal _)
    (start : (d.joint 0 (Nat.zero_le n)).read g ∉ maximalIdeal _ ^ 2)
    (finish : (d.joint n le_rfl).read h ∉ maximalIdeal _ ^ 2)
    (approx : g*h - s z ∈ maximalIdeal _ ^ (n+2)) :
    (∃ w, IsUnit w ∧ z = PowerSeries.X^(n+1) * w) ∧ d.Profile g h := by
  obtain ⟨⟨w,hw,e⟩,a⟩ := d.thickness time hh start finish approx
  refine ⟨⟨w,hw,e⟩,fun i l r => ?_⟩
  obtain ⟨u,v⟩ := a i l r
  rw [e,map_mul,map_pow,time] at approx
  exact ⟨u,v,(d.inside i l r).complementary (by omega : i ≤ n+1) u v (hw.map s) approx⟩
end

end
end EPI.FastChain.Thickness
