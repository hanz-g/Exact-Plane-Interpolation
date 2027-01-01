import EPIPaperICommonMain094
/-! Paper I. The two conclusions with the numerical tests written out, over a single locus
meeting any prescribed countable list of open conditions. Natural subtraction in the dimension
formulas takes the positive part. The map in the square case is the given jet evaluation. -/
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


/-- Both paper statements, including strict nefness of the closed cap.
The extra countable family is chosen after the exceptional polynomials. -/
theorem manuscript_pair (L : Type u) [Field L] [CharZero L] [Uncountable L] :
    ∃ F : (TenOrders × ℕ) → MvPolynomial (Ten × Bool) L,
      (∀ a, F a ≠ 0) ∧
      (∀ (J : Type) [Countable J] (U : J → (Ten → L × L) → Prop),
        (∀ j, principalGood (U j)) → ∃ p, (∀ j, U j p) ∧
          ∀ a, MvPolynomial.eval (components p) (F a) ≠ 0) ∧
      ∀ p, (∀ a, MvPolynomial.eval (components p) (F a) ≠ 0) →
        ∃ inj : Function.Injective p,
        (∀ d m : ℕ,
          Module.finrank L (Cohomology (strict p (coords d (EPI.TenSmall.orders m))) 0) =
            (d+2).choose 2 - 10*(m+1).choose 2 ∧
          (χ d m = 0 → ∃ b : AmbientTop L d ≃ₗ[L] lineJets (EPI.TenSmall.orders m) p d,
            b.toLinearMap = evaluation (EPI.TenSmall.orders m) p d)) ∧
        (∀ q : TenOrders, (∀ i, 0 < q i) →
          let R := Real.sqrt (∑ i, (q i : ℝ)^2)
          let M := (∑ i, (q i : ℝ))/10
          let θ := Real.sqrt (∑ i, ((q i : ℝ)/R-1/Real.sqrt 10)^2)
          (θ ≤ 0.000425 → 1581139 ≤ R → 500000 ≤ M) ∧
          ((θ ≤ 0.000003 ∨ (θ ≤ 0.000425 ∧
            (500000 ≤ M ∨ 1581139 ≤ R ∨ ∃ j : ℕ, R = j))) →
          ∀ d : ℕ,
            Module.finrank L (Cohomology (strict p (coords d q)) 0) =
              (d+2).choose 2 - ∑ i,(q i+1).choose 2 ∧
            ((d+2).choose 2 = ∑ i,(q i+1).choose 2 →
              ∃ b : AmbientTop L d ≃ₗ[L] lineJets q p d, b.toLinearMap = evaluation q p d) ∧
            (Function.Injective (evaluation q p d) ∨ Function.Surjective (evaluation q p d)))) ∧
        ∀ w : Ten → ℝ, ∑ i,w i^2 = 1 →
          ∑ i,(w i-1/Real.sqrt 10)^2 ≤ (0.000425 : ℝ)^2 →
          ∀ (B : (general p).IdealSheafData) [IsIntegral B.subscheme] (c : B.IsEffectiveCartier),
            0 < form L (ten inj) (divisor c) (1,w) := by
  obtain ⟨F,z,u,g⟩ := very_general_locus.{u,0} L
  refine ⟨F,z,u,fun p h => ?_⟩
  have j := g p h
  have b := theoremB094 j
  refine ⟨j.inj,theoremA j,?_,b.2.2⟩
  intro q pos R M θ
  refine ⟨b.2.1 q pos,?_⟩
  intro dIn d
  have ok : RangeB094 q := dIn
  have pair := b.1 q pos ok d
  exact ⟨pair.1,pair.2,(rank_094 j (Or.inr ⟨pos,ok⟩) d).1⟩

/-- Integer test for the two closed caps in Theorem B. The input moments are the sum and the sum
of squares of ten positive orders. -/
def capCheck094 (s n : ℕ) : Bool :=
  decide (10*n*1999999999991^2 ≤ s^2*2000000000000^2 ∨
    (10*n*3199999711^2 ≤ s^2*3200000000^2 ∧
      (5000000 ≤ s ∨ n = n.sqrt ^ 2)))

private theorem capSmall094 (h : ∀ i, 0 < q i) :
    angle q ≤ 0.000003 ↔
      10*(∑ i,q i^2)*1999999999991^2 ≤ (∑ i,q i)^2*2000000000000^2 := by
  rw [chord_compare h (by norm_num) (by norm_num)]
  exact_mod_cast (show 10*((∑ i,q i^2:ℕ):ℝ)*(1-(0.000003:ℝ)^2/2)^2 ≤ ((∑ i,q i:ℕ):ℝ)^2 ↔
    10*((∑ i,q i^2:ℕ):ℝ)*1999999999991^2 ≤ ((∑ i,q i:ℕ):ℝ)^2*2000000000000^2 from
    by constructor <;> intro t <;> linarith only [t])

private theorem capLarge094 (h : ∀ i, 0 < q i) :
    angle q ≤ 0.000425 ↔
      10*(∑ i,q i^2)*3199999711^2 ≤ (∑ i,q i)^2*3200000000^2 := by
  rw [chord_compare h (by norm_num) (by norm_num)]
  exact_mod_cast (show 10*((∑ i,q i^2:ℕ):ℝ)*(1-(0.000425:ℝ)^2/2)^2 ≤ ((∑ i,q i:ℕ):ℝ)^2 ↔
    10*((∑ i,q i^2:ℕ):ℝ)*3199999711^2 ≤ ((∑ i,q i:ℕ):ℝ)^2*3200000000^2 from
    by constructor <;> intro t <;> linarith only [t])

private theorem integral_norm094 :
    (∃ r : ℕ, radius (realOrders q) = r) ↔
      (∑ i,q i^2) = (Nat.sqrt (∑ i,q i^2))^2 := by
  simp only [order_radius_eq]
  constructor
  · rintro ⟨r,h⟩
    rw [h]
    have a := Nat.sqrt_le (r^2)
    have b := Nat.lt_succ_sqrt (r^2)
    rw [← sq] at a b
    have e : Nat.sqrt (r^2) = r := by
      rcases lt_trichotomy (Nat.sqrt (r^2)) r with c|c|c
      · exact (b.not_ge (Nat.pow_le_pow_left c 2)).elim
      · exact c
      · exact (a.not_gt (Nat.pow_lt_pow_left c (by decide : 2 ≠ 0))).elim
    rw [e]
  · exact fun h => ⟨_,h⟩

/-- Equivalence to the numerical *range* in the article. Failure of this
test implies no statement about interpolation outside that range. -/
theorem capCheck094_iff (p : ∀ i, 0 < q i) :
    capCheck094 (∑ i,q i) (∑ i,q i^2) = true ↔ RangeB094 q := by
  have m : (5000000 ≤ ∑ i,q i) ↔ 500000 ≤ average q := by
    rw [average, ← Nat.cast_sum, le_div_iff₀ (by norm_num : (0:ℝ)<10)]
    rw [show (500000:ℝ)*10 = 5000000 by norm_num]
    exact_mod_cast Iff.rfl
  rw [capCheck094, decide_eq_true_eq, ← capSmall094 p, ← capLarge094 p,
    m, ← integral_norm094, RangeB094]
  apply or_congr_right
  exact ⟨fun z => ⟨z.1,z.2.imp_right Or.inr⟩,fun z => ⟨z.1,z.2.elim Or.inl
    (fun u => u.imp_left (norm_implies_mean094 p z.1))⟩⟩

theorem exact_of_capCheck094 [Infinite K] (g : EPI.Ten.VeryGeneral v)
    (p : ∀ i, 0 < q i) (t : capCheck094 (∑ i,q i) (∑ i,q i^2) = true) :
    ∀ d : ℕ, Exact093 v q d :=
  (theoremB094 g).1 q p ((capCheck094_iff p).mp t)

/-- Cohomology in terms of the same two integer moments. Subtraction in
the natural numbers takes the positive part in each direction. -/
theorem dimensions_of_capCheck094 [Infinite K] (g : EPI.Ten.VeryGeneral v)
    (p : ∀ i, 0 < q i) (t : capCheck094 (∑ i,q i) (∑ i,q i^2) = true) (d : ℕ) :
    let a := (d+1)*(d+2)/2
    let b := ((∑ i,q i^2) + (∑ i,q i))/2
    Module.finrank K (Cohomology (strict v (coords d q)) 0) = a - b ∧
    Module.finrank K (Cohomology (strict v (coords d q)) 1) = b - a := by
  have h := (rank_094 g (Or.inr ⟨p,(capCheck094_iff p).mp t⟩) d).2
  have a : tri (d+1) = (d+1)*(d+2)/2 := by
    have u : 2*tri (d+1) = (d+1)*(d+2) := tri_double (d+1)
    omega
  have b : jetLength q = ((∑ i,q i^2) + (∑ i,q i))/2 := by
    have u := jet_double q
    simp only [mul_add,mul_one,← pow_two,Finset.sum_add_distrib] at u
    omega
  rw [ten_chi,expected,a,b] at h
  dsimp only
  omega

end
end EPI.Incidence.Coble.GeometricNef
