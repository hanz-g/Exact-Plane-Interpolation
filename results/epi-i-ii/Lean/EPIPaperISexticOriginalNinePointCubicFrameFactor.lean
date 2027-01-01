import EPI.WeightedGraph
import EPIPaperISexticOriginalNinePointCubicPair
import EPIPaperISexticOriginalBelowDegreeSix
import EPIPaperISexticOriginalZDehomogeneous

/-! The old frame cubic, pulled back along the original homogeneous Φ, has exactly its eighteen
indicated linear factors. This is not a global coordinate trivialization on the old blow-up. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev OriginalSexticOtherBranchIndex (i : ActualE0PairIndex) :=
  OriginalSexticNineOtherMarks i × Bool

def originalSexticOtherBranchParam (i : ActualE0PairIndex)
    (e : OriginalSexticOtherBranchIndex i) : K :=
  EPI.Roster.embed K (EPI.Roster.model.branch (e.2,e.1.1))

theorem originalSexticOtherBranchParam_injective (i : ActualE0PairIndex) :
    Function.Injective (originalSexticOtherBranchParam K i) := by
  intro e f h
  have hh : ((e.2,e.1.1) : ActualE0BranchIndex) = (f.2,f.1.1) :=
    EPI.Roster.model_separated K (congrArg (fun a : K => a^2) h)
  exact Prod.ext (Subtype.ext (congrArg (fun z : ActualE0BranchIndex => z.2) hh))
    (congrArg (fun z : ActualE0BranchIndex => z.1) hh)

def originalSexticCubicZ (i : ActualE0PairIndex) : K[X] :=
  literalEndpointParameter K 0 (literalSexticSubstitution K (originalSexticNinePointCubic K i).1)

def originalSexticOtherBranchProduct (i : ActualE0PairIndex) : K[X] :=
  EPI.Cubic.divisor (originalSexticOtherBranchParam K i) (fun _ => 1)

theorem originalSexticOtherBranchProduct_read (i : ActualE0PairIndex) :
    originalSexticOtherBranchProduct K i = Finset.univ.prod
      (fun e : OriginalSexticOtherBranchIndex i => X - C (originalSexticOtherBranchParam K i e)) := by
  simp only [originalSexticOtherBranchProduct, EPI.Cubic.divisor, pow_one]

theorem originalSexticOtherBranchProduct_degree (i : ActualE0PairIndex) :
    (originalSexticOtherBranchProduct K i).natDegree = 18 := by
  rw [originalSexticOtherBranchProduct, EPI.Cubic.divisor_degree]
  simp [OriginalSexticOtherBranchIndex, Fintype.card_prod]

theorem originalSexticCubicZ_nonzero_and_degree (i : ActualE0PairIndex) :
    originalSexticCubicZ K i ≠ 0 ∧ (originalSexticCubicZ K i).natDegree ≤ 18 := by
  let p : SexticPlanePoly K := (originalSexticNinePointCubic K i).1
  let b : Poly K := literalSexticSubstitution K p
  have hp : MvPolynomial.IsHomogeneous p 3 := (originalSexticNinePointCubic K i).2
  have hb : MvPolynomial.IsHomogeneous b 18 :=
    literalSexticSubstitution_homogeneous K 3 p hp
  have hb₀ : b ≠ 0 := by
    intro h
    exact originalSexticNinePointCubic_ne_zero K i
      (originalSexticSubstitution_eq_zero_of_degree_lt_six K p
        (hp.totalDegree_le.trans_lt (by decide)) h)
  change literalEndpointParameter K 0 b ≠ 0 ∧ (literalEndpointParameter K 0 b).natDegree ≤ 18
  exact ⟨fun h => hb₀ (originalZDehom_eq_zero_of_homogeneous K b hb h),
    originalZDehom_natDegree_le K b hb⟩

theorem originalSexticCubicZ_eval_other (i : ActualE0PairIndex)
    (e : OriginalSexticOtherBranchIndex i) :
    (originalSexticCubicZ K i).eval (originalSexticOtherBranchParam K i e) = 0 := by
  rw [originalSexticCubicZ, originalZDehom_eval]
  exact originalSexticNinePointCubic_allOtherBranches K i e.1.1 e.1.property e.2

theorem originalSexticCubicZ_frame_factor (i : ActualE0PairIndex) :
    ∃ c : K, c ≠ 0 ∧ originalSexticCubicZ K i = Polynomial.C c * originalSexticOtherBranchProduct K i := by
  let F : K[X] := originalSexticCubicZ K i
  let D : K[X] := originalSexticOtherBranchProduct K i
  obtain ⟨hF,hn⟩ := originalSexticCubicZ_nonzero_and_degree K i
  have hdvd : D ∣ F := by
    change originalSexticOtherBranchProduct K i ∣ F
    rw [originalSexticOtherBranchProduct_read]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro e _ f _ hef
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((originalSexticOtherBranchParam_injective K i).ne hef)))
    · intro e _
      exact Polynomial.dvd_iff_isRoot.mpr (originalSexticCubicZ_eval_other K i e)
  obtain ⟨g,hg⟩ := hdvd
  have hg₀ : g ≠ 0 := by
    intro hz
    apply hF
    change F = 0
    rw [hg,hz,mul_zero]
  have hD₀ : D ≠ 0 :=
    (EPI.Cubic.divisor_monic (originalSexticOtherBranchParam K i) (fun _ => 1)).ne_zero
  have hlead : D.leadingCoeff * g.leadingCoeff ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hD₀) (Polynomial.leadingCoeff_ne_zero.mpr hg₀)
  have hdeg := Polynomial.natDegree_mul' hlead
  have hD : D.natDegree = 18 := originalSexticOtherBranchProduct_degree K i
  change F.natDegree ≤ 18 at hn
  rw [← hg,hD] at hdeg
  have hgdeg : g.natDegree = 0 := by omega
  have hgc : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgdeg
  have hcoeff : g.coeff 0 ≠ 0 := by
    intro hc
    apply hg₀
    rw [hgc,hc,map_zero]
  exact ⟨g.coeff 0, hcoeff, hg.trans ((congrArg (fun q : K[X] => D*q) hgc).trans (mul_comm _ _))⟩

theorem originalSexticCubicZ_at_omitted_pair_ne_zero (i : ActualE0PairIndex) (s : Bool) :
    (originalSexticCubicZ K i).eval (EPI.Roster.embed K (EPI.Roster.model.branch (s,i))) ≠ 0 := by
  let a := EPI.Roster.embed K (EPI.Roster.model.branch (s,i))
  obtain ⟨c,hc,h⟩ := originalSexticCubicZ_frame_factor K i
  change (originalSexticCubicZ K i).eval a ≠ 0
  rw [h, Polynomial.eval_mul, Polynomial.eval_C, originalSexticOtherBranchProduct_read, Polynomial.eval_prod]
  apply mul_ne_zero hc
  apply Finset.prod_ne_zero_iff.mpr
  intro e _
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  apply sub_ne_zero.mpr
  intro he
  have hh : ((s,i) : ActualE0BranchIndex) = (e.2,e.1.1) :=
    EPI.Roster.model_separated K (congrArg (fun z : K => z^2) he)
  exact e.1.property (congrArg (fun z : ActualE0BranchIndex => z.2) hh).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
