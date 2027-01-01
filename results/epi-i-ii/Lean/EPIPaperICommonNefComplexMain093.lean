import EPIPaperICommonEqualMainTheorems093
import EPIPaperICommonNefJetExact

/-! I, Theorems A and B over the complex numbers. A countable family of proper algebraic exceptions and the original jet-evaluation ranks. -/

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

section
/-! Maximal rank for the original sheaf evaluation in every degree covered by A or B. -/
variable {q : TenOrders}

/-- Equal orders, allowing zero, or any of the positive-order cases in B. -/
def Weights093 (q : TenOrders) : Prop :=
  (∃ n : ℕ, q = EPI.TenSmall.orders n) ∨ ((∀ j, 0 < q j) ∧ RangeB q)

theorem plane_093 (g : EPI.Ten.VeryGeneral v) (a : Weights093 q) (d : ℕ) :
    planeExact q v (d+1) := by
  rcases a with ⟨n,rfl⟩|⟨p,h⟩
  · exact (statement_iff g.inj d n).mp (theoremA g d n)
  exact (g.minimum q _).trans (b_formula mixed_strip_093 strip_upper_093 p h d).1

/-- The actual map from plane sections to the ten local line quotients
has maximal rank. Its kernel and cokernel have the expected dimensions. -/
theorem rank_093 (g : EPI.Ten.VeryGeneral v) (a : Weights093 q) (d : ℕ) :
    (Function.Injective (evaluation q v d) ∨ Function.Surjective (evaluation q v d)) ∧
    Module.finrank K (Cohomology (strict v (coords d q)) 0) =
      (euler K (system (ten g.inj) d q)).toNat ∧
    Module.finrank K (Cohomology (strict v (coords d q)) 1) =
      (-euler K (system (ten g.inj) d q)).toNat := by
  have z := plane_093 g a d
  have t := (eval_maximal q v d).mp z
  refine ⟨t,?_,(cohomological_rank g.inj d q).mp t⟩
  rw [← betti_strict g.inj]
  exact (plane_exact_iff g.inj d q).mp z
end

section
/-! Spell out the very general condition by countably many proper algebraic exceptions. -/
universe w

/-- One countable family of nonempty principal opens suffices. Its
intersection meets any further countable list of generically satisfiable
conditions. The choice does not depend on a proposed interpolation formula. -/
theorem very_general_locus (K : Type u) [Field K] [CharZero K] [Uncountable K] :
    ∃ F : (TenOrders × ℕ) → MvPolynomial (Ten × Bool) K,
      (∀ a, F a ≠ 0) ∧
      (∀ (J : Type w) [Countable J] (U : J → (Ten → K × K) → Prop),
        (∀ j, principalGood (U j)) → ∃ v, (∀ j, U j v) ∧
          ∀ a, MvPolynomial.eval (components v) (F a) ≠ 0) ∧
      ∀ v, (∀ a, MvPolynomial.eval (components v) (F a) ≠ 0) → EPI.Ten.VeryGeneral v := by
  classical
  choose F b c using fun a : TenOrders × ℕ => minimum_single (K:=K) a.1 a.2
  refine ⟨F,?_,?_,fun v h => ⟨(c (0,0) v (h _)).1,fun q d => (c (q,d) v (h _)).2⟩⟩
  · intro a t
    obtain ⟨_,s⟩ := b a
    exact s (by rw [t,map_zero])
  intro J _ U h
  let Q := fun (a : TenOrders × ℕ) (v : Ten → K × K) =>
    MvPolynomial.eval (components v) (F a) ≠ 0
  have u : ∀ j, principalGood (Sum.elim Q U j) := by
    rintro (a|j)
    · exact ⟨F a,b a,fun _ t => t⟩
    exact h j
  obtain ⟨v,r⟩ := countable_open _ u
  exact ⟨v,fun j => r (.inr j),fun a => r (.inl a)⟩
end

section
/-! Both main results, including maximal rank of the line jet map, on one very general complex locus. -/
/-- A and B on the complement of one countable exceptional family
in the complex affine chart of the ordered configuration space. -/
theorem complex_093 :
    ∃ F : (TenOrders × ℕ) → MvPolynomial (Ten × Bool) ℂ,
      (∀ a, F a ≠ 0) ∧
      (∀ U : (Ten → ℂ × ℂ) → Prop, principalGood U →
        ∃ p, U p ∧ ∀ a, MvPolynomial.eval (components p) (F a) ≠ 0) ∧
      ∀ p, (∀ a, MvPolynomial.eval (components p) (F a) ≠ 0) →
        ∃ g : EPI.Ten.VeryGeneral p, TheoremOneOne p ∧ TheoremB093 g ∧
          ∀ q : TenOrders, Weights093 q → ∀ d : ℕ,
            Function.Injective (evaluation q p d) ∨ Function.Surjective (evaluation q p d) := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨F,h,u,z⟩ := very_general_locus.{0,0} ℂ
  refine ⟨F,h,?_,?_⟩
  · intro U c
    obtain ⟨p,b,y⟩ := u Unit (fun _ => U) (fun _ => c)
    exact ⟨p,b (),y⟩
  intro p hp
  have g := z p hp
  exact ⟨g,theoremA g,theoremB g,fun _ a d => (rank_093 g a d).1⟩
end

end
end EPI.Incidence.Coble.GeometricNef
