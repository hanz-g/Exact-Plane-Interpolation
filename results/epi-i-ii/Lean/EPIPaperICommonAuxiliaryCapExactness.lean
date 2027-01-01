import EPIPaperICommonAuxiliaryRadii
import EPIPaperICommonNefJetStatement
import EPIPaperICommonNefJetHomogeneousRange
import EPIPaperICommonAuxiliaryCapMinima

/-! Homogeneous interpolation and the smaller angular caps on the blowup, including the unscaled extension. -/

namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)

variable {w : Ten → ℝ} {U : Set (Ten → ℝ)}

open Scheme.IdealSheafData TopologicalSpace Order
open EPI.PolynomialJet Bridge
variable {X : Scheme.{u}} {I J : X.IdealSheafData}

open TauCeti.AlgebraicGeometry (SchemeWeilDivisor CodimensionOnePoint)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

open EPI.Ten.Nagata
variable {A : Div}
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open BiranII.OriginalSelectedPlaneHomogeneousSections
open EPI.CobleOriginalPlaneExactSquareEvaluation
open EPI.TenSmall EPI.Sextic
variable {d n : ℕ} {m : Ten → ℕ}
attribute [local instance] planeOver
open EPILinearEquivCokernelOfSquare
open EPI.Roster.Direct
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open BiranII.SelectedOriginalPlaneJetSite
variable (p : K × K)
attribute [local instance] mark_maximal chartAlgebra stalk_localizes
attribute [local instance] groundAt ground_tower
open EPIPaperI.CriticalProperRelativeTwistFrame
attribute [local instance] lineScalars line_tower
open EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Mixed.Effective EPI.Quartet.Criteria
variable {q : TenOrders}

section
/-! Cohomology of the marked blowup and evaluation at the local line jets. -/
def Exact093 (v : Ten → K × K) (q : TenOrders) (d : ℕ) : Prop :=
  Module.finrank K (Cohomology (strict v (coords d q)) 0) =
    (d+2).choose 2 - ∑ i,(q i + 1).choose 2 ∧
  ((d+2).choose 2 = ∑ i,(q i + 1).choose 2 →
    ∃ b : AmbientTop K d ≃ₗ[K] lineJets q v d, b.toLinearMap = evaluation q v d)

theorem exact093_of_formula (h : Formula q d) (g : EPI.Ten.VeryGeneral v) :
    Exact093 v q d := by
  have a : planeExact q v (d+1) := (g.minimum q _).trans h.1
  have b : tri (d+1) = (d+2).choose 2 := original_plane_tri_eq_binomial _
  have c : BiranII.jetLength q = ∑ i,(q i+1).choose 2 := by
    unfold jetLength
    exact Finset.sum_congr rfl (fun i _ => original_plane_tri_eq_binomial _)
  have t := (plane_exact_iff g.inj d q).mp a
  rw [ten_chi,expected,b,c,betti_strict] at t
  exact ⟨by omega,fun y => eval_iso g.inj a (by rw [ten_chi,expected,b,c,y];simp)⟩

theorem theoremA093 (g : EPI.Ten.VeryGeneral v) (z : EPI.Ten.Nagata.StripUpper) :
    TheoremOneOne v :=
  (full_eq g.inj).mpr ((all_iff g).mpr (strip_iff_all.mp z))

theorem theoremC1093 (g : EPI.Ten.VeryGeneral v) (s : ∀ j, MixedStrip j)
    (p : ∀ i, 0 < q i) (n : Varied q) (a : RangeC1 q) (d : ℕ) : Exact093 v q d :=
  exact093_of_formula (c1_formula s p n a d) g

def TheoremB093 (g : EPI.Ten.VeryGeneral v) :=
  (∀ q : TenOrders, (∀ i, 0 < q i) → RangeB q → ∀ d : ℕ, Exact093 v q d) ∧
  (∀ q : TenOrders, (∀ i, 0 < q i) → angle q ≤ 0.0003 →
    1600000 ≤ radius (realOrders q) → 500000 ≤ average q) ∧
  ∀ w : Ten → ℝ, ∑ i,w i^2 = 1 → ∑ i,(w i-1/EPI.Tail.r)^2 ≤ (0.0003:ℝ)^2 →
    GeometricNef.Strict g.inj 1 w

theorem theoremB093 [Infinite K] (g : EPI.Ten.VeryGeneral v)
    (s : ∀ j, MixedStrip j) (z : EPI.Ten.Nagata.StripUpper) : TheoremB093 g :=
  ⟨fun _ p a d => exact093_of_formula (b_formula s z p a d) g,fun _ => norm_implies_mean,
    fun _ => b_real (s .large) g⟩
end

section
/-! Extension of the integral-norm condition to the surface without an equal-ray hypothesis. -/
theorem exact093_of_square_window (g : EPI.Ten.VeryGeneral v) (s : MixedStrip .large)
    (p : ∀ i, 0 < q i) (a : angle q ≤ 0.0003)
    {l : ℕ} (h : l^2 ≤ ∑ i, q i^2) (b : (∑ i, (q i + 1)^2) < (l+4)^2)
    (d : ℕ) : Exact093 v q d :=
  exact093_of_formula (s.square_window p (le_trans a (by norm_num [Row.rho])) h b d) g

theorem exists_least_varied_exact093 (g : EPI.Ten.VeryGeneral v) (s : MixedStrip .large) :
    ∃ q : TenOrders, (∀ i, 0 < q i) ∧ Varied q ∧ angle q ≤ 0.0003 ∧ ¬RangeB q ∧
      (∀ m : TenOrders, (∀ i, 0 < m i) → Varied m → angle m ≤ 0.0003 →
        (∑ i, q i) ≤ (∑ i, m i) ∧ (∑ i,q i^2) ≤ (∑ i,m i^2) ∧
          ((∑ i,q i^2) = ∑ i,m i^2 → ∃ k, ∀ i, m i = if i=k then 1001 else 1000)) ∧
      ∀ d : ℕ, Exact093 v q d := by
  obtain ⟨p,n,h,t⟩ := first_values
  refine ⟨first_second,p,n,first_second_range.2.1,first_second_range.2.2,?_,
    fun d => exact093_of_formula (first_second_exact s d) g⟩
  intro m b c y
  rw [h,t]
  obtain ⟨a,d⟩ := least_second b c y
  exact ⟨a,d,fun e => minimum_unique ((least_second_iff b c y).mpr e.symm) e.symm⟩
end

end
end EPI.Incidence.Coble.GeometricNef
