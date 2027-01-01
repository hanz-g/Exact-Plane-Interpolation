import EPIPaperICommonClosedRealNef

/-! Exact dimensions, sections and the integral effectivity criterion in the wider strips -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation
open EPI.Tail (U root_bounds floorSum)
open EPI.Tail.Middle (admissible)
open Filter Topology Module Finset
universe u
variable {D : Div} {P : Powers} {z : ℚ} {K : Type u} [Field K]
variable {v : Ten → K × K} {m : ℝ}
open EPI.Moment.Rotation.Wide

open EPI.Mixed.Effective
open EPI.Incidence.Marked
variable {j : Row} {g : Strip} {i : ℤ}
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.IntegralSpecialization

open EPI.Quartet.Criteria
variable {q : TenOrders} {d l : ℕ}

section
/-! Effective orders in a proportional strip are positive and lie in the original closed cap -/
/-- The gap uses the ten natural orders, including zero entries. -/
def gap (q : TenOrders) (d : ℕ) := (d:ℝ)-(∑ i,(q i:ℝ))/EPI.Tail.r

theorem signed_gap (q : TenOrders) (d : ℕ) :
    Effective.Ten.gap (signed q) d = gap q d := by
  simp only [Effective.Ten.gap,Effective.Ten.total,gap,signed,Int.cast_sum,Int.cast_natCast]

theorem MixedStrip.recover (s : MixedStrip j) (p : 0 < d)
    (l : j=.large → 1581139 ≤ d) (b : gap q d ≤ j.rho^2/2*d)
    (e : 0 < genericDim q (d+1)) : InCap j q := by
  rw [← signed_gap] at b
  have a : (0:ℝ) < d := by exact_mod_cast p
  obtain ⟨u,t,m⟩ := Effective.Ten.recover a ((Effective.Ten.gap_iff _ _ _).mp b)
    (fun k => by exact_mod_cast l k) (s.passes e)
  rw [(actual_scale q).2.2] at t
  refine ⟨fun i => ?_,t,fun k => Or.inl ?_⟩
  · exact_mod_cast (show (0:ℤ) < q i from u i)
  rw [← (actual_scale q).2.1]
  exact m k

theorem formula_of_empty (a : genericDim q (d+1) = 0) : Formula q d := by
  have y := le_antisymm (a.trans_le (Nat.zero_le _)) (expected_le (d+1) q)
  exact ⟨y,(genericDim_eq_iff _ _).mp y⟩

theorem MixedStrip.gap_mixed (s : MixedStrip j) (n : Varied q) (p : 0 < d)
    (l : j=.large → 1581139 ≤ d) (b : gap q d ≤ j.rho^2/2*d) : Formula q d := by
  rcases Nat.eq_zero_or_pos (genericDim q (d+1)) with e|e
  · exact formula_of_empty e
  exact s.all_degrees (s.recover p l b e) n d

theorem MixedStrip.gap_all (s : MixedStrip j) (h : EPI.Ten.Nagata.StripUpper)
    (p : 0 < d) (l : j=.large → 1581139 ≤ d) (b : gap q d ≤ j.rho^2/2*d) :
    Formula q d := by
  rcases Nat.eq_zero_or_pos (genericDim q (d+1)) with e|e
  · exact formula_of_empty e
  exact s.complete (EPI.Ten.Nagata.strip_iff_all.mp h) (s.recover p l b e) d
end

section
/-! Effectivity on the marked blowup, including the integral equality case -/
theorem plane_orders (q : TenOrders) (d : ℕ) : ordersOf (planeData q d) = q := by
  funext i
  exact Int.toNat_natCast _

theorem plane_index (q : TenOrders) (d : ℕ) :
    (tri (d+1):ℤ)-jetLength q = euler (planeData q d) := by
  have a := cost_exact (planeData q d) (fun i => Int.natCast_nonneg _)
  rw [plane_orders] at a
  have b := cast_tri (d+1)
  have c := twice_euler (planeData q d)
  rw [norm_formula,k_formula] at c
  simp only [planeData,Nat.cast_add,Nat.cast_one] at a b c ⊢
  linarith only [a,b,c]

theorem plane_positive (g : EPI.Ten.VeryGeneral v) :
    Effective v (planeData q d) ↔ 0 < genericDim q (d+1) := by
  have h : ((planeData q d).1).toNat = d := Int.toNat_natCast _
  rw [← g.minimum,Effective,and_iff_right (show 0 ≤ (planeData q d).1 from Int.natCast_nonneg _),
    sections,h,plane_orders]
  exact PlaneProduct.pos_iff.symm

theorem Formula.effectivity (y : Formula q d) (g : EPI.Ten.VeryGeneral v) :
    Effective v (planeData q d) ↔ Kdot (planeData q d) ≤
      EPI.Incidence.Coble.norm (planeData q d) := by
  rw [plane_positive g,y.1]
  have b := twice_euler (planeData q d)
  have a := plane_index q d
  omega
end

section
/-! All integral totals at the two enlarged constants, and the newly covered third total -/
def GapConclusion (q : TenOrders) (d : ℕ) : Prop :=
  Formula q d ∧ ∀ {K : Type u} [Field K] {v : Ten → K × K}, EPI.Ten.VeryGeneral v →
    EPI.Ten.Sections q v d (tri (d+1)-jetLength q) ∧
    (Effective v (planeData q d) ↔ Kdot (planeData q d) ≤
      EPI.Incidence.Coble.norm (planeData q d))

theorem Formula.conclusion (y : Formula q d) : GapConclusion.{u} q d :=
  ⟨y,fun {_} _ {_} g => ⟨y.sections g,y.effectivity g⟩⟩

theorem gap_every_degree (s : MixedStrip .all) (h : EPI.Ten.Nagata.StripUpper)
    (a : 0 < d) (b : gap q d ≤ 0.0000000000045*d) : GapConclusion.{u} q d := by
  apply Formula.conclusion
  refine s.gap_all h a (by simp) ?_
  norm_num [Row.rho] at b ⊢
  exact b

theorem gap_large_degree (s : MixedStrip .large) (h : EPI.Ten.Nagata.StripUpper)
    (a : 1581139 ≤ d) (b : gap q d ≤ 0.0000000903125*d) : GapConclusion.{u} q d := by
  apply Formula.conclusion
  refine s.gap_all h (by omega) (fun _ => a) ?_
  norm_num [Row.rho] at b ⊢
  exact b

theorem third_total (s : MixedStrip .large) (h : EPI.Ten.Nagata.StripUpper)
    (a : 22713734 ≤ ∑ i,q i) : GapConclusion.{u} q 7182714 := by
  apply gap_large_degree s h (by norm_num)
  rw [← signed_gap]
  have v : 22713734 ≤ Effective.Ten.total (signed q) := by
    unfold Effective.Ten.total signed
    exact_mod_cast a
  simpa only [Nat.cast_ofNat] using (Effective.Ten.least_total _).mpr v
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
