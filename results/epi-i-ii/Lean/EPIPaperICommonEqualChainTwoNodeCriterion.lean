import EPIPaperICommonEqualChainOneGerm
import EPIPaperICommonChainCompletedPoles

/-! I, §7.1. Equivalence of the four pole inequalities, the two resolved chains and regularity on the two completed nodes. Independence of subdivision and of the compatible local frames. -/

namespace EPI.FastChain.EqualRay
noncomputable section
set_option autoImplicit false
open Finset Polynomial Module
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open EPI.Incidence.Coble EPI.Mixed
universe u v
variable {K : Type u} [Field K] {d n : ℕ}
  {b : Fin 3 → K} {E : ℤ} {p : ℕ → K[X]}
  {t : EPI.Moment.Rotation.Model d n} {S : Subdivision t} {N : ℕ}

section
/-! The three finite orders and the reflected degree cut are independent of the integral translation. -/
def PoleBounds (t : EPI.Moment.Rotation.Model d n) (b : Fin 3 → K) (E : ℤ)
    (p : ℕ → K[X]) : Prop :=
  (∀ i, i < t.a → ∀ j, (X-C (b j))^(t.P j (t.a-1)-t.P j i).toNat ∣ p i) ∧
  ∀ i, i < t.a → p i ≠ 0 → ((p i).natDegree:ℤ) ≤ E + Line.total t.P (t.a-1) + t.R i

theorem translated_degree (t : EPI.Moment.Rotation.Model d n) (E : ℤ) (i : ℕ) :
    E + Line.total (first t) t.r.n + last t i = E + Line.total t.P (t.a-1) + t.R i := by
  rw [last_eq]
  change E + Line.total (move t.P (transfer d n)) (t.a-1) + compensate t.R (transfer d n) i = _
  rw [total_move,compensate]
  omega

theorem fourOrders_iff (hN : ∀ i, i ≤ t.r.n → (p i).natDegree ≤ N) :
    (Chart.OrderTest (b 0) p t.r.n (first t 0 t.r.n) (first t 0) ∧
      Chart.OrderTest (b 1) p t.r.n (first t 1 t.r.n) (first t 1)) ∧
    (Chart.OrderTest (b 2) p t.r.n (first t 2 t.r.n) (first t 2) ∧
      Chart.OrderTest 0 (backwards N p) t.r.n
        ((N:ℤ)-(E+Line.total (first t) t.r.n)) (last t)) ↔ PoleBounds t b E p := by
  rw [fourth_test_iff hN]
  have w (i : ℕ) (j : Fin 3) : first t j t.r.n - first t j i = t.P j (t.a-1)-t.P j i :=
    sub_sub_sub_cancel_right ..
  simp only [Chart.OrderTest,index_iff,w,translated_degree,PoleBounds]
  constructor
  · rintro ⟨⟨h₀,h₁⟩,h₂,h₃⟩
    refine ⟨?_,h₃⟩
    intro i hi j
    fin_cases j
    · exact h₀ i hi
    · exact h₁ i hi
    · exact h₂ i hi
  · rintro ⟨h,l⟩
    exact ⟨⟨fun i hi => h i hi 0,fun i hi => h i hi 1⟩,fun i hi => h i hi 2,l⟩
end

section
/-! All four sheared branch rings read the identical pole bounds. No special choice of ring or frame. -/
variable {R₀ R₁ R₂ R₃ : Type v} [CommRing R₀] [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [IsDomain R₀] [IsDomain R₁] [IsDomain R₂] [IsDomain R₃]
    {a : Chart (b 0) p t.r.n R₀} {c : Chart (b 1) p t.r.n R₁}
    {g : Chart (b 2) p t.r.n R₂} {h : Chart 0 (backwards N p) t.r.n R₃}

theorem bothChains_iff (S : Subdivision t)
    (hN : ∀ i, i ≤ t.r.n → (p i).natDegree ≤ N)
    (ha : a.t ∣ a.f) (hc : c.t ∣ 1-c.f) (hg : g.t ∣ g.f) (hh : h.t ∣ 1+h.f) :
    Along a c (inner 15 S.k) (S.big.degree t.r.n) (first t 0 t.r.n) (first t 1 t.r.n) ∧
    Along g h (inner 5 S.k) (S.small.degree t.r.n)
      (first t 2 t.r.n) ((N:ℤ)-(E+Line.total (first t) t.r.n)) ↔ PoleBounds t b E p := by
  obtain ⟨v₀,v₁,v₂,v₃⟩ := S.ramps
  obtain ⟨hl,hl',hs,hs',_⟩ := S.fit
  norm_cast at hl hl' hs hs'
  rw [along_iff (U:=first t 0) (W:=revLevel t.r.n (first t 1))
      (fun i hi => (S.sharp i ((index_iff t i).mp hi)).1),
    along_iff (U:=first t 2) (W:=revLevel t.r.n (last t))
      (fun i hi => (S.sharp i ((index_iff t i).mp hi)).2),
    a.start_iff v₀ hl hl' ha,c.second_iff v₁ hl hl' hc,
    g.start_iff v₂ (sub_pos.mpr hs') (by linarith only [hs]) hg,
    h.fourth_iff v₃ hs hs' hh,fourOrders_iff hN]
end

section
/-! Remove both exceptional chains in favor of ordinary functions in the two completed nodal quotient rings. -/
variable {a : Chart (b 0) p t.r.n (PowerSeries K)} {c : Chart (b 1) p t.r.n (PowerSeries K)}
    {g : Chart (b 2) p t.r.n (PowerSeries K)} {h : Chart 0 (backwards N p) t.r.n (PowerSeries K)}

theorem bothNodes_iff (S : Subdivision t)
    (hN : ∀ i, i ≤ t.r.n → (p i).natDegree ≤ N)
    (ha : a.t ∣ a.f) (hc : c.t ∣ 1-c.f) (hg : g.t ∣ g.f) (hh : h.t ∣ 1+h.f)
    (ua : a.t = PowerSeries.X) (uc : c.t = PowerSeries.X)
    (ug : g.t = PowerSeries.X) (uh : h.t = PowerSeries.X) :
    AtNode a c (inner 15 S.k) (S.big.degree t.r.n) (first t 0 t.r.n) (first t 1 t.r.n) ∧
    AtNode g h (inner 5 S.k) (S.small.degree t.r.n)
      (first t 2 t.r.n) ((N:ℤ)-(E+Line.total (first t) t.r.n)) ↔ PoleBounds t b E p := by
  rw [atNode_iff ua uc (U:=first t 0) (W:=revLevel t.r.n (first t 1))
      (fun i hi => S.fit.big S.big i hi (positive t)),
    atNode_iff ug uh (U:=first t 2) (W:=revLevel t.r.n (last t))
      (fun i hi => S.fit.small S.small i hi (positive t)),
    bothChains_iff S hN ha hc hg hh]
end

section
/-! Supply the four actual charts, including the reciprocal one. This removes existential choices of subdivision, rings and cap from the pole criterion. -/
theorem PoleBounds.branches (hp : PoleBounds t b E p) (S : Subdivision t) :
    Branches.{u} S b E p := by
  obtain ⟨N,hN⟩ := common_cap t.r.n p
  let a := completedChart (b 0) p t.r.n 0 1 1
  let c := completedChart (b 1) p t.r.n 1 1 1
  let g := completedChart (b 2) p t.r.n 0 1 1
  let h := completedChart 0 (backwards N p) t.r.n (-1) 1 1
  have ha : a.t ∣ a.f := dvd_zero _
  have hc : c.t ∣ 1-c.f := by change c.t ∣ (1:PowerSeries K)-1; rw [sub_self]; exact dvd_zero _
  have hg : g.t ∣ g.f := dvd_zero _
  have hh : h.t ∣ 1+h.f := by change h.t ∣ (1:PowerSeries K)+ -1; rw [add_neg_cancel]; exact dvd_zero _
  exact ⟨PowerSeries K, inferInstance, inferInstance, PowerSeries K, inferInstance, inferInstance,
    PowerSeries K, inferInstance, inferInstance, PowerSeries K, inferInstance, inferInstance,
    N,a,c,g,h,hN,ha,hc,hg,hh,(bothChains_iff S hN ha hc hg hh).mpr hp⟩

theorem branches_iff (S : Subdivision t) :
    Branches.{u} S b E p ↔ PoleBounds t b E p :=
  ⟨fun h => h.poles,fun hp => hp.branches S⟩

theorem change_subdivision {S' : Subdivision t} (h : Branches.{v} S b E p) :
    Branches.{u} S' b E p :=
  (branches_iff S').mpr h.poles
end

end
end EPI.FastChain.EqualRay
