import EPIPaperICommonNullThresholds
import EPIPaperICommonPrimitiveCosts

/-! Primitive strictly nef integral null classes and their largest attainable total -/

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
/-! The cap thresholds and every admissible total are unchanged under primitivity -/
variable {S : ℕ}

theorem fits_primitive (p : 0 < d) (h : ParityCut.Fits j d S) :
    ∃ q : TenOrders, (∑ i,q i) = S ∧ (∑ i,q i^2) = d^2 ∧
      angle q ≤ j.rho ∧ EPI.TenTotals.Primitive q := by
  have a : 3*d ≤ S := by
    apply lots_of_orders
    have b := height_iff.mp h.1
    cases j <;> norm_num [Row.rho] at b <;> linarith only [b,Nat.cast_nonneg (α:=ℝ) d]
  have f := (EPI.TenTotals.null_iff a).mpr h.2
  have e := lt_of_le_of_ne h.2.2.1 (EPI.Roster.Upper.nonsquare _ _ p)
  obtain ⟨q,u,k,b⟩ := (EPI.TenTotals.primitive_iff a le_rfl e).mpr f
  exact ⟨q,u,k,(null_direction p k).mpr (by rw [u];exact h.1),b⟩

theorem primitive_null_iff [Infinite K] (s : MixedStrip j) (g : EPI.Ten.VeryGeneral v)
    (p : 0 < d) :
    (∃ q : TenOrders, (∑ i,q i) = S ∧ angle q ≤ j.rho ∧
      EPI.TenTotals.Primitive q ∧ NullSystem g q d) ↔ ParityCut.Fits j d S := by
  constructor
  · rintro ⟨q,t,f,_,c⟩
    exact (direction_iff p).mp ⟨q,t,c.isotropic,f⟩
  intro h
  obtain ⟨q,t,k,f,b⟩ := fits_primitive p h
  refine ⟨q,t,f,b,s.null_system g p ?_ k⟩
  rw [gap_total,t]
  exact height_iff.mp h.1

theorem primitive_threshold [Infinite K] (s : MixedStrip j) (g : EPI.Ten.VeryGeneral v)
    (a : ParityCut.last j < d) :
    ∃ q : TenOrders, (∑ i,q i) = ParityCut.choose j d ∧ angle q ≤ j.rho ∧
      EPI.TenTotals.Primitive q ∧ NullSystem g q d :=
  (primitive_null_iff s g (lt_of_le_of_lt (Nat.zero_le _) a)).mpr (ParityCut.always a)
end

section
/-! The exact largest total from a single integer square root -/
open EPI.TenTotals
variable {S : ℕ}

def nullPeak (d : ℕ) := d%2+2*((Nat.sqrt (10*d^2-5)-d%2)/2)

theorem peak_root (p : 0 < d) (h : d%2=S%2) :
    S ≤ nullPeak d ↔ S^2+5 ≤ 10*d^2 := by
  have k : 1 ≤ d^2 := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have u : 1 ≤ Nat.sqrt (10*d^2-5) := Nat.le_sqrt.mpr (by omega)
  rw [nullPeak,show S^2+5 ≤ 10*d^2 ↔ S ≤ Nat.sqrt (10*d^2-5) by
      rw [Nat.le_sqrt,← pow_two];omega]
  omega

theorem peak_iff (p : 0 < d) :
    ParityCut.Fits j d S ↔
      j.cosine*EPI.Tail.r*d ≤ S ∧ d%2 = S%2 ∧ S ≤ nullPeak d := by
  constructor
  · rintro ⟨l,h,a,b,c⟩
    refine ⟨l,h,(peak_root p h).mpr ?_⟩
    have u := EPI.Roster.Upper.nonsquare S d p
    have x := square_mod_eight d
    have y := square_mod_eight S
    have w := square_mod_two d
    have z := square_mod_two S
    omega
  rintro ⟨l,h,b⟩
  have u := (peak_root p h).mp b
  exact ⟨l,h,by omega,by omega,by omega⟩

theorem to_peak (p : 0 < d) (h : ParityCut.Fits j d S) :
    ParityCut.Fits j d (nullPeak d) := by
  obtain ⟨l,_,k⟩ := (peak_iff p).mp h
  exact (peak_iff p).mpr ⟨l.trans (by exact_mod_cast k),by unfold nullPeak;omega,le_rfl⟩

theorem primitive_greatest [Infinite K] (s : MixedStrip j) (g : EPI.Ten.VeryGeneral v)
    (a : ParityCut.last j < d) :
    IsGreatest {S : ℕ | ∃ q : TenOrders, (∑ i,q i) = S ∧ angle q ≤ j.rho ∧
      EPI.TenTotals.Primitive q ∧ NullSystem g q d} (nullPeak d) := by
  have p : 0 < d := lt_of_le_of_lt (Nat.zero_le _) a
  exact ⟨(primitive_null_iff s g p).mpr (to_peak p (ParityCut.always a)),
    fun _ t => ((peak_iff p).mp ((primitive_null_iff s g p).mp t)).2.2⟩

theorem peak_sample : nullPeak 7182714 = 22713736 := by
  have u : 22713736 ≤ Nat.sqrt (10*7182714^2-5) := Nat.le_sqrt.mpr (by decide +kernel)
  have v : ¬ 22713737 ≤ Nat.sqrt (10*7182714^2-5) := by rw [Nat.le_sqrt];decide +kernel
  unfold nullPeak
  omega
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
