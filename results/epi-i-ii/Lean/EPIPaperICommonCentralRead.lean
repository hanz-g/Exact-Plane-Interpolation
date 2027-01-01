import EPICentralTopCoefficients
import EPILinkedActualTests
import EPIPlaneTestOnOneArc
import EPIPaperIAlgebraicGermSmoothing
import EPIPaperIConormalSmoothing

/-! Read a predecessor and the top coefficient at any representative of the same leading extension class. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) {D T A B : Div} {x y : coeffRing K} {q p a c w : ℕ}

open CentralJets Cusp Germ MarkedCharts

attribute [local instance 2100] Field.toCommRing
variable {v : Ten → K × K} {W : Variables → PowerSeries K} {f s : Bin K}
  {r : TestRow fast → K} {l : TestRow slow → K}

theorem central_read [Infinite K] {z : TestRow A → K} {u : CoeffCol A → PowerSeries K}
    (M : MarkedCharts v b A x q) (e₀ : Seam.unpack u = x)
    (t : truncated A b (q-1) x) (k : leadingClass v A q b u = classOfRow v A z)
    (hq : 0 < q) (ha : 0 < a) (D : Div) (y : coeffRing K) (p c : ℕ) :
    finrank K (symbols D b x y q p a c (q*a-1)) ≤
      finrank K (space M.curve D (fibre K y) z q p a c (a-1)) ∧
    topImages D b x y p a c hq ≤ CentralJets.output M.curve D (fibre K y) z q p a c := by
  subst x
  obtain ⟨e,h⟩ := cut_read u (truncated_rows (A:=A) (b:=b) (u:=u) hq t) M rfl k D y p a c
  exact ⟨(M.previous_dimension D y p c hq ha).trans_eq (h _),
    (M.top_inclusion hq).trans (le_of_eq e)⟩

end
end EPI.Incidence.Coble.TwoWeights.Disk
