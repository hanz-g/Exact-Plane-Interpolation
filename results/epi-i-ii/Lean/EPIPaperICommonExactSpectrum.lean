import EPIPaperICommonMaximumTotal
import EPIPaperICommonFourPairs

/-! Every kernel dimension at all totals in three strips, with onto jets for nonnegative index -/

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
/-! Exact dimension values for all orders with the same total -/
variable {S T : ℕ}

variable {t : ℕ}

def ExactTotal (d S : ℕ) : Prop := ∀ q : TenOrders, (∑ i,q i) = S → Formula q d

def Spectrum (d S : ℕ) : Prop :=
  ∀ t : ℕ, (∃ q : TenOrders, (∑ i,q i) = S ∧ genericDim q (d+1) = t) ↔
    t ≤ EPI.TenTotals.count d S

theorem ExactTotal.upper (h : ExactTotal d S) (p : ∑ i,q i = S) :
    genericDim q (d+1) ≤ EPI.TenTotals.count d S := by
  rw [(h q p).1,EPI.TenTotals.count,← p]
  exact Nat.sub_le_sub_left (EPI.TenTotals.minimum q) _

theorem ExactTotal.spectrum (h : ExactTotal d S)
    (b : EPI.TenTotals.count d S ≤ (S/10)^2) : Spectrum d S := by
  intro t
  constructor
  · rintro ⟨q,p,rfl⟩
    exact h.upper p
  intro z
  obtain ⟨q,p,_,u⟩ := EPI.TenTotals.dimension_list b z
  exact ⟨q,p,(h q p).1.trans u⟩

theorem Spectrum.actual (h : Spectrum d S) (g : EPI.Ten.VeryGeneral v) (t : ℕ) :
    (∃ q : TenOrders, (∑ i,q i) = S ∧ EPI.Ten.Sections q v d t) ↔
      t ≤ EPI.TenTotals.count d S := by
  rw [← h t]
  constructor
  · rintro ⟨q,p,y⟩
    exact ⟨q,p,(g.minimum _ _).symm.trans y.1⟩
  rintro ⟨q,p,y⟩
  exact ⟨q,p,g.sections ((g.minimum _ _).trans y)⟩
end

section
/-! The same fixed total realizes all intermediate kernel dimensions with surjective jets -/
variable {S T : ℕ}

theorem ExactTotal.onto (h : ExactTotal d S)
    (b : EPI.TenTotals.count d S ≤ (S/10)^2)
    (u : 0 ≤ EPI.TenTotals.index d S) {t : ℕ} (p : t ≤ EPI.TenTotals.count d S) :
    ∃ q : TenOrders, (∑ i,q i) = S ∧ BiranII.jetLength q+t = tri (d+1) ∧
      ∀ {K : Type u} [Field K] {v : Ten → K × K}, EPI.Ten.VeryGeneral v →
        EPI.Ten.Sections q v d t ∧ Function.Surjective (atSites q v (d+1)) := by
  obtain ⟨q,k,y,f⟩ := EPI.TenTotals.dimension_list b p
  have m : BiranII.jetLength q+t = tri (d+1) := by
    rw [EPI.TenTotals.index] at u
    rw [EPI.TenTotals.count] at p y
    omega
  refine ⟨q,k,m,?_⟩
  intro L _ v g
  have e : planeExact q v (d+1) := (g.minimum _ _).trans (h q k).1
  exact ⟨g.sections (e.trans f),space_onto q v _ (by omega) e⟩

theorem ExactTotal.square (h : ExactTotal d S)
    (b : EPI.TenTotals.count d S ≤ (S/10)^2)
    (u : 0 ≤ EPI.TenTotals.index d S) :
    ∃ q : TenOrders, (∑ i,q i) = S ∧ BiranII.jetLength q = tri (d+1) ∧
      ∀ {K : Type u} [Field K] {v : Ten → K × K}, EPI.Ten.VeryGeneral v →
        Function.Bijective (atSites q v (d+1)) := by
  obtain ⟨q,k,y,_⟩ := ExactTotal.onto.{u} h b u (Nat.zero_le _)
  refine ⟨q,k,y,?_⟩
  intro L _ v g
  exact bijective_of_square ((g.minimum _ _).trans (h q k).1) y.symm
end

section
/-! Sufficient room for every dimension at all three explicit widths -/
variable {S T : ℕ}

theorem lots_of_orders (h : shortfall d S ≤ 0.001*d) : 3*d ≤ S := by
  rw [shortfall,sub_le_comm,le_div_iff₀ root_pos] at h
  have y := mul_le_mul_of_nonneg_left root_bounds.1.le (Nat.cast_nonneg (α:=ℝ) d)
  exact_mod_cast (show 3*(d:ℝ) ≤ S by linarith only [h,y])

theorem spectrum_room (l : 0 < d) (b : shortfall d S ≤ 0.0000000903125*d) :
    EPI.TenTotals.count d S ≤ (S/10)^2 := by
  have w : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  by_cases t : 100 ≤ d
  · exact EPI.TenTotals.count_le t (lots_of_orders (by linarith only [b,w]))
  by_contra! g
  have y := above_edge (EPI.TenTotals.count_iff.mp (lt_of_le_of_lt (Nat.zero_le _) g))
  have e : errorTerm d ≤ 1/16 := by
    rw [errorTerm,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [show (1:ℝ) ≤ d by exact_mod_cast l]
  rw [drift] at y
  linarith only [y,e,b,root_bounds.1,show (d:ℝ) < 100 by exact_mod_cast lt_of_not_ge t]

theorem absolute_room (l : 500000 ≤ d) (b : shortfall d S ≤ 0.0816) :
    EPI.TenTotals.count d S ≤ (S/10)^2 := by
  exact EPI.TenTotals.count_le (by omega)
    (lots_of_orders (by linarith only [b,show (500000:ℝ) ≤ d by exact_mod_cast l]))
end

section
/-! All fixed totals in each strip, including the largest one from degree 4400000 -/
variable {S T : ℕ}

structure FullRange (d S : ℕ) : Prop where
  exact : ExactTotal d S
  room : EPI.TenTotals.count d S ≤ (S/10)^2

theorem FullRange.spectrum (p : FullRange d S) : Spectrum d S := p.exact.spectrum p.room

theorem every_range (s : MixedStrip .all) (h : EPI.Ten.Nagata.StripUpper)
    (l : 0 < d) (b : shortfall d S ≤ 0.0000000000045*d) : FullRange d S := by
  refine ⟨?_,spectrum_room l (by linarith only [b,Nat.cast_nonneg (α:=ℝ) d])⟩
  intro q u
  exact (gap_every_degree.{0} s h l (by rwa [gap_total,u])).1

theorem large_range (s : MixedStrip .large) (h : EPI.Ten.Nagata.StripUpper)
    (l : 1581139 ≤ d) (b : shortfall d S ≤ 0.0000000903125*d) : FullRange d S := by
  refine ⟨?_,spectrum_room (by omega) b⟩
  intro q u
  exact (gap_large_degree.{0} s h l (by rwa [gap_total,u])).1

theorem at_maximum (d : ℕ) :
    shortfall d (EPI.TenTotals.answer d) < drift+errorTerm d+1/EPI.Tail.r := by
  have e := below_edge (first_excluded d)
  rw [shortfall,Nat.cast_add,Nat.cast_one,add_div] at e
  rw [shortfall]
  linarith only [e]

theorem maximum_in_range (l : 4400000 ≤ d) :
    shortfall d (EPI.TenTotals.answer d) ≤ 0.0000000903125*d := by
  have a : (4400000:ℝ) ≤ d := by exact_mod_cast l
  have e : errorTerm d < 0.00000003 := by
    rw [errorTerm,div_lt_iff₀ (by positivity)]
    linarith only [a]
  have u : 1/EPI.Tail.r < 0.316228 := (div_lt_iff₀ root_pos).mpr
    (by linarith only [root_bounds.1])
  have w := at_maximum d
  unfold drift at w
  linarith only [w,e,u,a,root_bounds.2]

theorem maximum_range (s : MixedStrip .large) (h : EPI.Ten.Nagata.StripUpper)
    (l : 4400000 ≤ d) : FullRange d (EPI.TenTotals.answer d) :=
  large_range s h (by omega) (maximum_in_range l)

variable [CharZero K] [IsAlgClosed K] {e : FieldOfDefinition →+* K}
    {w : Ten → Geometric K × Geometric K} {F B : Bin (Geometric K)}
    {b : Fin 2 → Geometric K} {Zg : FastContacts.Family e w F}
variable {u : LocalModel e w F B b Zg}

theorem FixedRanks.range (r : FixedRanks u) (s : MixedStrip .large)
    (h : EPI.Ten.Nagata.StripUpper) (l : 500000 ≤ d) (b : shortfall d S ≤ 0.0816) :
    FullRange d S :=
  ⟨fun _ p => r.absolute s h l (by rwa [gap_total,p]),absolute_room l b⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
