import EPIPlaneKernelOpen

/-! A single pair of jet representatives works simultaneously for *all* divisor
classes, speeds and powers on a fixed labelled configuration. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals


attribute [local instance 2100] Field.toCommRing
open MvPolynomial hiding X C constantCoeff
variable {d n j m : ℕ}

open PlaneBlowup
variable {A : Div}

open EPI.Incidence.Coble.Cusp

namespace CentralJets
open MarkedCharts
variable {B T : Div} {z z' : TestRow A → K}

open EPI.CobleVeryGeneralCountableAvoidance

abbrev Indices := Div × ℕ × ℕ × ℕ × ℕ

def Optimal (v : Ten → K × K) (f s : Bin K)
    (u : TestRow fast → K) (l : TestRow slow → K) : Prop :=
  ∀ D q p a c z w, planeCount D v f s u l q p a c ≤ planeCount D v f s z w q p a c

theorem optimal_family (v : Ten → K × K) (f s : Bin K) :
    ∃ P : Indices → MvPolynomial Variables₂ K, (∀ i, P i ≠ 0) ∧
      ∀ x, (∀ i, eval x (P i) ≠ 0) → Optimal v f s (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  choose P h t using fun i : Indices => best_open v f s i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2
  refine ⟨P,h,?_⟩
  intro x hx D q p a c z w
  exact t (D,q,p,a,c) x (hx _) (Sum.elim z w)

theorem optimal_avoiding [Uncountable K] (v : Ten → K × K) (f s : Bin K)
    {J : Type v} [Countable J] (g : J → MvPolynomial Variables₂ K) (h : ∀ j, g j ≠ 0) :
    ∃ x, Optimal v f s (x ∘ Sum.inl) (x ∘ Sum.inr) ∧ ∀ j, eval x (g j) ≠ 0 := by
  obtain ⟨P,t,u⟩ := optimal_family v f s
  have hn : ∀ j, Sum.elim P g j ≠ 0 := by rintro (j|j); exact t j; exact h j
  obtain ⟨x,hx⟩ := exists_eval_ne_zero_countable (Sum.elim P g) hn
  exact ⟨x,u x (fun i => hx (.inl i)),fun j => hx (.inr j)⟩

theorem fixed_rows [Uncountable K] (v : Ten → K × K) (f s : Bin K) :
    ∃ u l, Optimal v f s u l := by
  obtain ⟨P,t,h⟩ := optimal_family v f s
  obtain ⟨x,hx⟩ := exists_eval_ne_zero_countable P t
  exact ⟨_,_,h x hx⟩

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
