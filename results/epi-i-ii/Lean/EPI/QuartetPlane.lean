import EPI.QuartetOpen
import EPI.PlaneChart
import EPI.ModularCriterion

/-! Specialization of the conditional odd test to the actual kernels of
atSites, with transfer to any characteristic-zero field. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Plane EPIShared.ActualAtSitesMatrix Filter
namespace Cluster
variable {I J : Type*}

theorem eval_injective : Function.Injective (@affineEvaluation K _) := by
  intro a b h
  have e : a.1 - 0 = b.1 - 0 := DFunLike.congr_fun h (xMinus 0)
  have f : a.2 - 0 = b.2 - 0 := DFunLike.congr_fun h (yMinus 0)
  exact Prod.ext (sub_left_inj.mp e) (sub_left_inj.mp f)

variable [CharZero K] (u : J ⊕ I → K × K) (n : J → ℕ) (q : I → Cluster K) (d : ℕ)

abbrev planeC := singles (frame K) affineEvaluation (sections K d) u n
abbrev planeF := outer (frame K) affineEvaluation (sections K d) u

variable [Fintype I] [Fintype J] [DecidableEq I]

theorem odd_minor (e : Function.Injective u)
    (h : OddTest (planeC u n d) q (planeF u d))
    (g : ∀ i, ∀ᶠ t in cofinite, PolarAt (planeC u n d) q (planeF u d) i t) :
    FullMinor (totalWeight n q) d := by
  obtain ⟨_,⟨x,hx⟩,f⟩ := chart_odd_test (frame K) affineEvaluation (sections K d) u n q
    (separate K) (eval_injective.comp e) h g
  have b := (f x hx).2
  rw [jets_eq,lower_dimension] at b
  exact fullMinor_of_exact (p:=x) b

theorem plane_odd_test (e : Function.Injective u)
    (h : OddTest (planeC u n d) q (planeF u d))
    (g : ∀ i, ∀ᶠ t in cofinite, PolarAt (planeC u n d) q (planeF u d) i t)
    (L : Type*) [Field L] [CharZero L] :
    genericExact L (totalWeight n q) d :=
  (genericExact_iff_fullMinor _ _).mpr (odd_minor u n q d e h g)

end Cluster

end
end EPI.Quartet
