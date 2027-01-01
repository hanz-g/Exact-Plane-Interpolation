import EPIPaperICommonCapPreserved
import EPIPaperIStripCriterion

/-! All degrees of the two closed caps from the two geometric rank problems -/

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
/-! From the proposed strip on nonconstant inputs to the two pointwise nef directions -/
def Varied (q : TenOrders) : Prop := ∃ i k, q i ≠ q k

theorem Varied.raise (n : Varied q) : Varied (above q) := by
  obtain ⟨i,k,b⟩ := n
  exact ⟨i,k,fun y => b (Nat.add_right_cancel y)⟩

theorem Varied.scale (n : Varied q) (p : 0 < l) : Varied (copiesOf l q) := by
  obtain ⟨i,k,b⟩ := n
  exact ⟨i,k,fun y => b (Nat.eq_of_mul_eq_mul_left p y)⟩

def MixedStrip (j : Row) : Prop :=
  ∀ q : TenOrders, InCap j q → Varied q →
    ∀ d : ℕ, radius (realOrders q) ≤ d → (d:ℝ) ≤ radius (realOrders q)+EPI.Tail.r-3 →
      upperAt q d

theorem MixedStrip.near (h : MixedStrip j) (k : InCap j q) (n : Varied q) :
    NearCopies q := by
  intro l p d _ t u
  apply h _ (k.copies p) (n.scale p)
  · rwa [radius_copies]
  rw [radius_copies]
  linarith only [u,root_bounds.1]

theorem MixedStrip.direction (h : MixedStrip j) (g : EPI.Ten.VeryGeneral v)
    (k : InCap j q) (n : Varied q) :
    EPI.Directional.positive v (unitOrder (realOrders q)) :=
  thin_positive g.minimum k.size.1 k.size.2 (h.near k n)

theorem MixedStrip.point (h : MixedStrip j) (g : EPI.Ten.VeryGeneral v)
    (k : InCap j q) (n : Varied q) : EPI.Adjoint.PointNef v q :=
  point_of_direction k.size.1 (h.direction g k n)
end

section
/-! Nonconstant orders in either closed cap at all degrees, including the two boundary degrees -/
def Formula (q : TenOrders) (d : ℕ) : Prop :=
  genericDim q (d+1) = tri (d+1)-jetLength q ∧ PrimeTest q (d+1)

theorem MixedStrip.all_degrees (h : MixedStrip j) (k : InCap j q) (n : Varied q)
    (d : ℕ) : Formula q d := by
  obtain ⟨v,g⟩ := EPI.Ten.very_general ℝ
  exact all_of_adjacent g.inj g.minimum (h.point g k n) (h.point g k.above_one n.raise)
    (fun a l u => h q k n a l (by linarith only [u,radius_above q])) d

theorem Formula.sections (t : Formula q d) (g : EPI.Ten.VeryGeneral v) :
    EPI.Ten.Sections q v d (tri (d+1)-jetLength q) :=
  g.sections ((g.minimum _ _).trans t.1)

theorem Formula.over (t : Formula q d) (K : Type*) [Field K] [CharZero K] :
    genericExact K q (d+1) := (genericExact_iff_primeTest _ _).mpr t.2

theorem MixedStrip.complete (h : MixedStrip j) (e : EPI.Ten.Nagata.AllEqual)
    (k : InCap j q) (d : ℕ) : Formula q d := by
  by_cases b : Varied q
  · exact h.all_degrees k b d
  have c : q = EPI.TenSmall.orders (q 0) :=
    funext fun i => Classical.byContradiction fun n => b ⟨i,0,n⟩
  have r := e d (q 0)
  rw [EPI.Sextic.χ_pospart,← EPI.TenSmall.length_eq] at r
  rw [c]
  exact ⟨r,(genericDim_eq_iff _ _).mp r⟩
end

section
/-! A common model needs just the elliptic and genus-two ranks at sufficiently large denominators -/
variable [CharZero K] [IsAlgClosed K] {e : FieldOfDefinition →+* K}
    {w : Ten → Geometric K × Geometric K} {F B : Bin (Geometric K)}
    {b : Fin 2 → Geometric K} {Zg : FastContacts.Family e w F}
    {x : Site} {f : ℝ}


/-- The denominator cutoff may depend on the degree, the ordered marks and both powers.
All numerical, slot and normalization requirements are premises of the rank problem. -/
def CapRanks (u : LocalModel e w F B b Zg) (j : Row) : Prop :=
  ∀ q : TenOrders, InCap j q → Varied q →
    ∀ σ : Equiv.Perm Ten, CapOrder (signed q ∘ σ) →
    ∀ d : ℕ, radius (realOrders q) ≤ d → (d:ℝ) ≤ radius (realOrders q)+EPI.Tail.r-3 →
      let D := planeData (q ∘ σ) d
      ∀ (P : Powers) (x : Site) (f : ℝ), ∃ N : ℕ, ∀ z : ℚ, N < z.den →
        Trial j D P z x f → Extra j x f → Joint.{u} D P z →
        Ranks u.fast_smooth.actual u.smooth.actual D P z

variable {u : LocalModel e w F B b Zg}

theorem CapRanks.strip (t : CapRanks u j) : MixedStrip j := by
  intro q h n d l r
  obtain ⟨σ,g,c⟩ := prepare_cap u h n
  obtain ⟨P,x,f,s⟩ := c d l r
  obtain ⟨N,y⟩ := t q h n σ g d l r P x f
  obtain ⟨z,a,b,i,j,_,w⟩ := s N
  exact (w (y z a b i j)).1.le

theorem CapRanks.mixed (t : CapRanks u j) (k : InCap j q) (n : Varied q)
    (d : ℕ) : Formula q d :=
  t.strip.all_degrees k n d

theorem CapRanks.exact (t : CapRanks u j) (g : EPI.Ten.Nagata.StripUpper)
    (k : InCap j q) (d : ℕ) : Formula q d :=
  t.strip.complete (EPI.Ten.Nagata.strip_iff_all.mp g) k d
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
