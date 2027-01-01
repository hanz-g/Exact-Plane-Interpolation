import EPIPaperICommonThicknessComparePowers

/-! I, §7.1. The opposite simple zero and the product relation force a positive final slope. -/

namespace EPI.FastChain.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {E X Y : Scheme.{u}}

section
/-! I, §7.1. Approximation in the maximal ideal downstairs controls every exceptional component. A transverse linear term gives order one. -/
variable {y : Y} {c : X ⟶ Y} {j l : E ⟶ X} {p q : E} {t : Y.presheaf.stalk y}
variable [AlgebraicGeometry.IsIntegral E] {g : Y.presheaf.stalk y} {k : ℕ}

namespace Joint
variable (e : Joint j l p q c t)

theorem through_component (d : Internal j c t) (h : g ∈ maximalIdeal _) : e.b ∣ e.read g := by
  rw [← vanishing_kernel e.here e.first,read,toward_point _ _ (d.image _)]
  exact d.downstairs g h

theorem through_power (d : Internal j c t) (h : g ∈ maximalIdeal _ ^ k) :
    e.b^k ∣ e.read g := by
  have v : (maximalIdeal (Y.presheaf.stalk y)).map (fromPoint c e.x e.above) ≤
      Ideal.span {e.b} := Ideal.map_le_iff_le_comap.mpr fun a ha =>
    Ideal.mem_span_singleton.mpr (e.through_component d ha)
  rw [← Ideal.mem_span_singleton,← Ideal.span_singleton_pow]
  apply Ideal.pow_right_mono v
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

theorem simple (d : Internal j c t) (h : g ∈ maximalIdeal _)
    (s : e.read g ∉ maximalIdeal _ ^ 2) : ∃ v, IsUnit v ∧ e.read g = e.b * v := by
  obtain ⟨v,f⟩ := e.through_component d h
  refine ⟨v,?_,f⟩
  by_contra u
  apply s
  rw [f,pow_two]
  have t₀ : e.b ∈ maximalIdeal _ := by rw [e.maximal];exact Ideal.subset_span (by simp)
  exact Ideal.mul_mem_mul t₀ u

theorem first_order [AlgebraicGeometry.IsIntegral X] (d : Internal j c t)
    (s : e.read g ∉ maximalIdeal _ ^ 2) : ¬ d.Divides g 2 := by
  intro w
  have h := d.local_dvd e.here e.above e.first (e.time ▸ dvd_mul_left _ _) w
  have b : e.b ∈ maximalIdeal _ := by rw [e.maximal];exact Ideal.subset_span (by simp)
  exact s (Ideal.mem_of_dvd _ h (Ideal.pow_mem_pow b 2))

end Joint
end

section
/-! I, §7.1. The final attachment determines both the exact base order and a strict rise at that end. -/
variable {y : Y} {c : X ⟶ Y} {j l : E ⟶ X} {p q : E} {t : Y.presheaf.stalk y}
variable [AlgebraicGeometry.IsIntegral E] {g : Y.presheaf.stalk y} {k : ℕ}
variable [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian E]
    [IsClosedImmersion j] [IsClosedImmersion l] {h : Y.presheaf.stalk y}
    {r : PowerSeries K →+* Y.presheaf.stalk y} {z : PowerSeries K}

/-- Reading the opposite simple zero determines the precise order of the
disk series and forces a positive last slope. -/
theorem Joint.terminal (e : Joint j l p q c t)
    (d : Internal j c t) (hp : Order.coheight p = 1) (hq : Order.coheight q = 1)
    (time : r PowerSeries.X = t) (hh : h ∈ maximalIdeal _)
    (lin : e.read h ∉ maximalIdeal _ ^ 2)
    (approx : g*h - r z ∈ maximalIdeal _ ^ (k+2))
    {u} (v : d.generic g = d.generic t ^ k * u) (hu : residue j u ≠ 0) :
    (∃ w, IsUnit w ∧ z = PowerSeries.X^(k+1) * w) ∧ 1 ≤ E.ord (residue j u) p := by
  obtain ⟨s,f⟩ := d.local_dvd e.here e.above e.first (e.time ▸ dvd_mul_left _ _) ⟨u,v⟩
  have ew := d.leading_eq e.here e.above e.time v f
  have hs : ¬ e.b ∣ s := by
    intro b
    have hb : fromPoint j p e.here s = 0 := by
      rw [← RingHom.mem_ker,e.first,Ideal.mem_span_singleton]
      exact b
    rw [hb,map_zero] at ew
    exact mul_ne_zero (pow_ne_zero _
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (e.nonzero hp))) hu ew
  obtain ⟨a,ha,fa⟩ := e.simple d hh lin
  have ord := e.through_power d approx
  unfold read at ord fa
  rw [map_sub,map_mul,f,fa] at ord
  obtain ⟨w,b,hb⟩ := last_cut (r:=(fromPoint c e.x e.above).comp r)
    (a:=e.a) (z:=z) (e.reverse.prime hq) (by rw [RingHom.comp_apply,time,e.time];rfl)
    (e.reverse.separate hp) hs ha ord
  have z₀ : fromPoint j p e.here (s - e.a^(k+1) * b) = 0 := by
    rw [← RingHom.mem_ker,e.first,Ideal.mem_span_singleton]
    exact hb
  rw [map_sub,sub_eq_zero,map_mul,map_pow] at z₀
  rw [z₀,map_mul,map_pow] at ew
  have L := order_bound hu hp e.parameter ew
  exact ⟨w,by omega⟩
end

section
/-! I, §7.1. The last step is strictly increasing. -/
variable {y : Y} {c : X ⟶ Y} {j l : E ⟶ X} {p q : E} {t : Y.presheaf.stalk y}
variable [AlgebraicGeometry.IsIntegral E] [E.Over (Spec (.of K))]
variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian E]
    [IsProper (E ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (E ↘ Spec (.of K))]
    {r : E ⟶ X} [IsClosedImmersion j] [IsClosedImmersion l] [IsClosedImmersion r]
    {P Q : E} {g : Y.presheaf.stalk y} {k m n : ℕ}
variable {h : Y.presheaf.stalk y} {s : PowerSeries K →+* Y.presheaf.stalk y}
    {z : PowerSeries K}

theorem Component.last_step (d : Component K j p q c t)
    (a : Joint j l p P c t) (b : Joint j r q Q c t)
    (hP : Order.coheight P = 1) (hQ : Order.coheight Q = 1)
    (v : d.Divides g k) (w : ¬ d.Divides g (k+1)) (u : a.a^m ∣ a.read g)
    (time : s PowerSeries.X = t) (hh : h ∈ maximalIdeal _)
    (lin : b.read h ∉ maximalIdeal _ ^ 2)
    (approx : g*h - s z ∈ maximalIdeal _ ^ (k+2)) :
    m < k ∧ ∃ w, IsUnit w ∧ z = PowerSeries.X^(k+1) * w := by
  obtain ⟨d₀,e,he⟩ := d.leading v w
  obtain ⟨z₀,t₀⟩ := b.terminal d.toInternal d.right.closed hQ time hh lin approx e he
  have L := a.neighbor d.toInternal d.left.closed hP e he u
  have T := d.balance e he
  exact ⟨by omega,z₀⟩
end

end
end EPI.FastChain.Thickness
