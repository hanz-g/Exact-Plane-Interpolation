import EPIPaperICommonEqualMainTheorems093
import EPIPaperICommonNefPaperSameBounds
import EPIPaperICommonNefBoundaryCorollary
import EPIPaperICommonNefNagataStrict
import EPIPaperICommonNefAllStrict
import EPIPaperICommonNefFullCone

/-! The same two upper bounds give the exact large-scale cap, the Nagata class and the boundary
conclusion on the marked blowup. -/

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
open EPI.Ten.Nagata EPI.Quartet.Asymptotic
variable {x : Ten → ℝ}
open EPI.Quartet.Criteria EPI.Mixed.Effective TwoWeights.Applications
open AlgebraicGerm.EqualRay (strip_upper_093 mixed_strip_093)

section
/-! The precise unequal-order conclusion and the existing wider estimates. -/
variable {q : TenOrders}

/-- Only the varied upper bound is needed for this cap estimate. -/
theorem unequal_093 (g : EPI.Ten.VeryGeneral v)
    (p : ∀ i, 0 < q i) (n : Varied q) (a : RangeC1 q) (d : ℕ) : Exact093 v q d :=
  theoremC1093 g mixed_strip_093 p n a d

/-- Retain the larger radii furnished by the very same estimates. -/
theorem quantitative_093 [Infinite K] (g : EPI.Ten.VeryGeneral v) :
    (∀ q : TenOrders, (∀ i, 0 < q i) →
      (angle q ≤ 0.000003 ∨ (angle q ≤ 0.000425 ∧
        (500000 ≤ average q ∨ 1581139 ≤ radius (realOrders q) ∨
          ∃ r : ℕ, radius (realOrders q) = r))) → ∀ d : ℕ, Exact093 v q d) ∧
    ∀ w : Ten → ℝ, ∑ i,w i^2 = 1 → ∑ i,(w i-1/EPI.Tail.r)^2 ≤ (0.000425:ℝ)^2 →
      Strict g.inj 1 w :=
  same_bounds_093 g mixed_strip_093 strip_upper_093
end

section
/-! Recover the cap on the marked blowup directly from the two upper bounds. -/
open EPI.Tail (root_bounds)
variable {j : Row}

theorem exact_above_093 (g : EPI.Ten.VeryGeneral v) {M : ℝ}
    (a : j = .large → 1581139 ≤ M) : ExactAbove g.inj (closedCap equalUnit j.rho) M := by
  intro q h l b d
  have r : angle q ≤ j.rho := by
    unfold angle
    rw [← sq_le_sq₀ (radius_nonneg _) j.parameters.1.le,BiranII.radius_sq]
    exact (real_cap_iff.mpr b).2.2
  have z := (mixed_strip_093 j).complete (strip_iff_all.mp strip_upper_093)
    (q:=q) ⟨h,r,fun p => .inr ((a p).trans l)⟩ d
  rw [ten_sections,g.minimum,expected,z.1]
  omega

/-- Both closed radii give actual boundary points, and the strict
intersection inequality holds all the way to the rim. -/
theorem closed_cap_093 [Infinite K] (g : EPI.Ten.VeryGeneral v) (j : Row) :
    Cap g.inj equalUnit j.rho := by
  refine ⟨⟨1581139,exact_above_093 g (fun _ => le_rfl)⟩,?_⟩
  intro w h
  have r := real_cap_iff.mpr h
  obtain ⟨u,v,t⟩ := (mixed_strip_093 j).closed_curves g h
  rw [cone_eq g.inj]
  refine ⟨r.coord,lt_of_lt_of_le ?_ r.weight,u,v,t⟩
  cases j <;> norm_num [Row.cosine,Row.rho] <;> linarith only [root_bounds.1]
end

section
/-! Paper I, Proposition 9.1 and Corollary 9.5 with the same explicit closed cap. -/
open EPI.Tail (root_bounds)

/-- In the scale of §9 (Euclidean norm divided by √10), not the
arithmetic mean, the large row gives a uniform threshold. Positivity
of all ten entries follows from the directional condition. -/
theorem uniform_093 (g : EPI.Ten.VeryGeneral v) :
    UniformAt g.inj equalUnit 0.000425 500001 := by
  intro m l h d
  have t := (le_div_iff₀ (by positivity : 0 < Real.sqrt 10)).mp l
  have b : (1581139:ℝ) ≤ BiranII.radius (realOrders m) := by
    apply le_trans _ t
    change (1581139:ℝ) ≤ 500001 * EPI.Tail.r
    linarith only [root_bounds.1]
  have z : 0 < BiranII.radius (realOrders m) := lt_of_lt_of_le (by norm_num) b
  have a : unitOrder (realOrders m) ∈ closedCap equalUnit Row.large.rho :=
    ⟨unit_order_norm _ z,h⟩
  have p := scaled_positive z (real_cap_iff.mpr a).coord
  rw [ten_chi]
  exact exact_above_093 g (fun _ => le_rfl) m p b a d

theorem proposition_9_1 (g : EPI.Ten.VeryGeneral v) : LargeScale g.inj equalUnit :=
  ⟨0.000425,500001,by norm_num,fun m l t d => uniform_093 g m l t.le d⟩

theorem isotropic_cap [Infinite K] (g : EPI.Ten.VeryGeneral v) :
    ClosedConclusion g.inj equalUnit := by
  refine ⟨0.000425,500001,by norm_num,by norm_num,uniform_093 g,fun w a b => ?_⟩
  obtain ⟨_,_,p,k,l⟩ := (closed_cap_093 g .large).2 w ⟨(sphere_equiv w).mpr a,b⟩
  exact ⟨k,l,p⟩
end

section
/-! The Nagata class and strict positivity on every irreducible curve of the surface. -/
open TauCeti.AlgebraicGeometry (CodimensionOnePoint)

/-- The unscaled class in Corollary 9.4. Only the homogeneous estimate is used. -/
theorem corollary_9_4 (g : EPI.Ten.VeryGeneral v) :
    (Real.sqrt 10,fun _ => 1) ∈ cone K (ten g.inj) :=
  (geometric_nagata_iff g).mpr
    (cofinal_of_ladder (ladder_of_tail 0 (fun d m _ => strip_upper_093 d m)))

theorem nagata_strict_093 [Infinite K] (g : EPI.Ten.VeryGeneral v) :
    Strict g.inj (Real.sqrt 10) (fun _ => 1) :=
  strict_of_nagata g (corollary_9_4 g)

/-- Evaluate directly on the reduced closure of an arbitrary codimension
one point. Cartier and integrality are consequences of the surface model. -/
theorem prime_intersection_093 [Infinite K] (g : EPI.Ten.VeryGeneral v)
    (w : Ten → ℝ) (a : ∑ j, w j ^ 2 = 1) (h : BiranII.radius (equalUnit-w) ≤ 0.000425)
    (x : CodimensionOnePoint (general v)) :
    0 < form K (ten g.inj) (divisor (codim_cartier g.inj x)) (1,w) := by
  have p := ((closed_cap_093 g .large).2 w ⟨(sphere_equiv w).mpr a,h⟩).2.2.1
  exact p _ (codim_cartier g.inj x)
end

end
end EPI.Incidence.Coble.GeometricNef
