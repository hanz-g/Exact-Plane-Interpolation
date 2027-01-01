import EPIPaperICommonNefComplexMain093
import EPIPaperICommonNefClosedPaperCap093

/-! Paper I, Theorem B.1 and Theorems A and B on one complex very general locus. -/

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
open EPI.Quartet.Criteria EPI.Mixed.Effective TwoWeights.Applications
open AlgebraicGerm.EqualRay (theoremA theoremB strip_upper_093 mixed_strip_093)
variable {q : TenOrders}

section
/-! Both theorems and the corresponding jet ranks on a common complex locus. -/
/-- The two ordinary rows of Theorem B.1, including the sufficient norm threshold. -/
def RangeB1_094 (q : TenOrders) :=
  angle q ≤ 0.000003 ∨
    (angle q ≤ 0.000425 ∧ (500000 ≤ average q ∨ 1581139 ≤ radius (realOrders q)))

/-- In Theorem B the larger radius also applies at every integral norm. -/
def RangeB094 (q : TenOrders) :=
  angle q ≤ 0.000003 ∨
    (angle q ≤ 0.000425 ∧ (500000 ≤ average q ∨ 1581139 ≤ radius (realOrders q) ∨
      ∃ r : ℕ, radius (realOrders q) = r))

theorem norm_implies_mean094 (p : ∀ i, 0 < q i) (a : angle q ≤ 0.000425)
    (u : 1581139 ≤ radius (realOrders q)) : 500000 ≤ average q :=
  ((cap_iff_pos (j:=.large) p).mp ⟨p,a,fun _ => Or.inr u⟩).2 rfl

theorem RangeB1_094.cap (p : ∀ i, 0 < q i) (a : RangeB1_094 q) : ∃ j, InCap j q := by
  rcases a with h|⟨h,k⟩
  · exact ⟨.all,p,h,by simp⟩
  exact ⟨.large,p,h,fun _ => k⟩

/-- Only the unequal strip input is used. In particular there is no appeal
to the homogeneous evaluation matrices in Theorem B.1. -/
theorem theoremB1_094 (g : EPI.Ten.VeryGeneral v)
    (p : ∀ i, 0 < q i) (n : Varied q) (a : RangeB1_094 q) (d : ℕ) : Exact093 v q d := by
  obtain ⟨j,h⟩ := a.cap p
  exact exact093_of_formula ((mixed_strip_093 j).all_degrees h n d) g

def TheoremB094 (g : EPI.Ten.VeryGeneral v) :=
  (∀ q : TenOrders, (∀ i, 0 < q i) → RangeB094 q → ∀ d : ℕ, Exact093 v q d) ∧
  (∀ q : TenOrders, (∀ i, 0 < q i) → angle q ≤ 0.000425 →
    1581139 ≤ radius (realOrders q) → 500000 ≤ average q) ∧
  ∀ w : Ten → ℝ, ∑ i,w i^2 = 1 → ∑ i,(w i-1/EPI.Tail.r)^2 ≤ (0.000425:ℝ)^2 →
    Strict g.inj 1 w

theorem theoremB094 [Infinite K] (g : EPI.Ten.VeryGeneral v) : TheoremB094 g :=
  ⟨(quantitative_093 g).1,fun _ => norm_implies_mean094,(quantitative_093 g).2⟩

/-- Theorem A, allowing zero, together with both rows and the integral-norm
clause of Theorem B. -/
def Weights094 (q : TenOrders) : Prop :=
  (∃ n : ℕ, q = EPI.TenSmall.orders n) ∨ ((∀ j, 0 < q j) ∧ RangeB094 q)

theorem plane_094 [Infinite K] (g : EPI.Ten.VeryGeneral v) (a : Weights094 q) (d : ℕ) :
    planeExact q v (d+1) := by
  rcases a with ⟨n,rfl⟩|⟨p,h⟩
  · exact (statement_iff g.inj d n).mp (theoremA g d n)
  have t := ((theoremB094 g).1 q p h d).1
  have b : tri (d+1) = (d+2).choose 2 := original_plane_tri_eq_binomial _
  have c : BiranII.jetLength q = ∑ i,(q i+1).choose 2 := by
    unfold jetLength
    exact Finset.sum_congr rfl (fun i _ => original_plane_tri_eq_binomial _)
  apply (plane_exact_iff g.inj d q).mpr
  rw [ten_chi,expected,b,c,betti_strict]
  omega

theorem rank_094 [Infinite K] (g : EPI.Ten.VeryGeneral v) (a : Weights094 q) (d : ℕ) :
    (Function.Injective (evaluation q v d) ∨ Function.Surjective (evaluation q v d)) ∧
    Module.finrank K (Cohomology (strict v (coords d q)) 0) =
      (euler K (system (ten g.inj) d q)).toNat ∧
    Module.finrank K (Cohomology (strict v (coords d q)) 1) =
      (-euler K (system (ten g.inj) d q)).toNat := by
  have z := plane_094 g a d
  have t := (eval_maximal q v d).mp z
  refine ⟨t,?_,(cohomological_rank g.inj d q).mp t⟩
  rw [← betti_strict g.inj]
  exact (plane_exact_iff g.inj d q).mp z

/-- One countable exceptional family for both conclusions on ordered complex points. -/
theorem complex_094 :
    ∃ F : (TenOrders × ℕ) → MvPolynomial (Ten × Bool) ℂ,
      (∀ a, F a ≠ 0) ∧
      (∀ U : (Ten → ℂ × ℂ) → Prop, principalGood U →
        ∃ p, U p ∧ ∀ a, MvPolynomial.eval (components p) (F a) ≠ 0) ∧
      ∀ p, (∀ a, MvPolynomial.eval (components p) (F a) ≠ 0) →
        ∃ g : EPI.Ten.VeryGeneral p, TheoremOneOne p ∧ TheoremB094 g ∧
          ∀ q : TenOrders, Weights094 q → ∀ d : ℕ,
            Function.Injective (evaluation q p d) ∨ Function.Surjective (evaluation q p d) := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨F,h,u,z⟩ := very_general_locus.{0,0} ℂ
  refine ⟨F,h,?_,?_⟩
  · intro U c
    obtain ⟨p,b,y⟩ := u Unit (fun _ => U) (fun _ => c)
    exact ⟨p,b (),y⟩
  intro p hp
  have g := z p hp
  exact ⟨g,theoremA g,theoremB094 g,fun _ a d => (rank_094 g a d).1⟩
end

end
end EPI.Incidence.Coble.GeometricNef
