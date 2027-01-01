import EPIPaperICommonExactSpectrum

/-! The interval at the maximum and the additional total in degree 7182714 -/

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
/-! At the last attainable sum obtain both a unique section and a square isomorphism -/
variable {S T : ℕ}

open EPI.TenTotals

theorem FullRange.endpoints (e : FullRange d S) (c : 0 < TenTotals.index d S) :
    (∃ q : TenOrders, (∑ i,q i) = S ∧ BiranII.jetLength q+1 = tri (d+1) ∧
      ∀ {K : Type u} [Field K] {v : Ten → K × K}, EPI.Ten.VeryGeneral v →
        EPI.Ten.Sections q v d 1 ∧ Function.Surjective (atSites q v (d+1))) ∧
    ∃ q : TenOrders, (∑ i,q i) = S ∧ BiranII.jetLength q = tri (d+1) ∧
      ∀ {K : Type u} [Field K] {v : Ten → K × K}, EPI.Ten.VeryGeneral v →
        Function.Bijective (atSites q v (d+1)) :=
  ⟨e.exact.onto e.room c.le (count_iff.mpr c),e.exact.square e.room c.le⟩

theorem top_interval (s : MixedStrip .large) (h : EPI.Ten.Nagata.StripUpper)
    (l : 4400000 ≤ d) (g : EPI.Ten.VeryGeneral v) :
    IsGreatest {S | GeometricTotal v d S} (answer d) ∧
      ∀ t : ℕ, (∃ q : TenOrders, (∑ i,q i) = answer d ∧ EPI.Ten.Sections q v d t) ↔
        t ≤ EPI.TenTotals.count d (answer d) :=
  ⟨(((s.totals_iff (d:=d) (by omega)).mpr (EqualTest.of_strip h d)).geometric g).1,
    (maximum_range s h l).spectrum.actual g⟩

theorem illustration (s : MixedStrip .large) (a : 22713734 ≤ S) : ExactTotal 7182714 S :=
  fun _ p => (third_total_mixed.{0} s (by rwa [p])).1
end

section
/-! Exact evaluation of the three balanced indices by multiplication and division -/
variable {S T : ℕ}

open EPI.TenTotals

def fastIndex (d S : ℕ) : ℤ :=
  (((d+1)*(d+1+1)/2:ℕ):ℤ) -
    ((10*(S/10*(S/10+1)/2)+S%10*(S/10+1):ℕ):ℤ)

theorem fastIndex_eq (d S : ℕ) : EPI.TenTotals.index d S = fastIndex d S := by
  simp only [EPI.TenTotals.index,EPI.TenTotals.cost,tri_formula,fastIndex]

theorem fastCount_eq (d S : ℕ) : TenTotals.count d S = (fastIndex d S).toNat := by
  rw [← fastIndex_eq,EPI.TenTotals.index,TenTotals.count]
  omega

theorem sample_counts :
    TenTotals.index 7182714 22713734 = 4008964 ∧
    TenTotals.index 7182714 22713735 = 1737590 ∧
    TenTotals.index 7182714 22713736 = -533784 := by
  simp only [fastIndex_eq]
  decide +kernel

theorem third_interval (s : MixedStrip .large) (g : EPI.Ten.VeryGeneral v) (t : ℕ) :
    (∃ q : TenOrders, (∑ i,q i) = 22713734 ∧ EPI.Ten.Sections q v 7182714 t) ↔
        t ≤ 4008964 := by
  have p := illustration s (S:=22713734) le_rfl
  have b : TenTotals.count 7182714 22713734 = 4008964 := by
    rw [fastCount_eq]
    decide +kernel
  rw [← b]
  exact (p.spectrum (by rw [b];decide +kernel)).actual g t
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
