import EPIPaperICommonOmitPredecessor

/-! With positive expected fast dimension and positive fast deficit, one-sided savings force an endpoint. -/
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

open EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
variable {H : Germ.Chart} {k : Ten × Fin 2} {J : Columns K}
variable {U : Coker v fast} {V : Coker v slow}

open EPI.ActualNormalConnecting
open BinaryFrame (OnDivisor Wspace LineFrame target obey along)
attribute [local instance] overClosed
open EPI.PolynomialJet
variable {i : Function.Injective v} {C : Realized K (strict v A)} {B₀ : Realized K (strict v B)}
  {σ : TestRow A → K} {Y : Actual v A f}



section
variable {χ tf ts ef es hf hs : ℤ}

/-- Assume only the two Euler lower bounds. Either one-sided numerical test
can succeed at just one endpoint of the elliptic interval. -/
theorem endpoint_tests (f : 0 < ef) (s : 0 ≤ es) (t : es ≤ ts) (w : ef < tf-1)
    (rf : max 0 (χ+(ef+es)-tf+1) ≤ hf) (rs : max 0 (χ+(ef+es)-ts) ≤ hs) :
    (hs + (ts-es) ≤ max 0 χ ↔ es = ts ∧ hs = 0) ∧
    (hf + (tf-1-ef) ≤ max 0 χ ↔
      es = 0 ∧ 0 < χ ∧ hf = χ+(ef+es)-tf+1) := by omega

theorem residual_allowance {d W M : ℤ} (l : d ≤ W) (b : W ≤ M)
    (x : hf + M ≤ max 0 χ) (y : hs + M - ef ≤ max 0 χ) :
    max (hf+d) (hs+W-ef) ≤ max 0 χ := by omega
end

end
end EPI.Incidence.Coble.TwoWeights.Disk
