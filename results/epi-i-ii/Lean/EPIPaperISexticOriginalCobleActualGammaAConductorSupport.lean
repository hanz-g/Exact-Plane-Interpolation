import EPIPaperISexticOriginalCobleActualABranchRationalGerm
import EPIPaperISexticOriginalCobleOriginalConductorTwentyBranchPolynomial
import Mathlib.Algebra.Polynomial.Div

/-! The conductor's actual normalized A-chart support is exactly the twenty
original ordered branches. We use its literal Laurent localization, so no
closed-point classification or algebraic closure of an abstract model intervenes. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev a := originalOrderedABranchParameter K
private abbrev f := (actualAChartXZPolynomial K).toRingHom
private abbrev E (j : ActualE0BranchIndex) := (originalOrderedABranchRead K j).toRingHom
private abbrev l (j : ActualE0BranchIndex) := (Polynomial.X : K[X])-Polynomial.C (a K j)
private abbrev P := originalCobleEulerAllBranchPolynomial K

private theorem actualBranchKernel_le_of_factor_mem (j : ActualE0BranchIndex)
    (q : PrimeSpectrum (SrcA K)) (h : f K (l K j) ∈ q.asIdeal) :
    (E K j).ker ≤ q.asIdeal := by
  let e := E K j
  let k : SrcZ K →+* SrcA K := zToA K
  let _ : Algebra (SrcZ K) (SrcA K) := k.toAlgebra
  let _ : IsLocalization.Away (zCoord K) (SrcA K) := AChart_localization K
  intro x hx
  have he : e x = 0 := RingHom.mem_ker.mp hx
  obtain ⟨n,d,hd⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (zCoord K)) x
  obtain ⟨p,hp⟩ := zPoly_surjective K n
  have hm : x * k d.val = k n := by
    rw [← hd]
    exact IsLocalization.mk'_spec (SrcA K) n d
  have hpn : f K p = k n := congrArg k hp
  have h0 : e (f K p) = 0 := by
    rw [hpn,← hm,map_mul e,he,zero_mul]
  have hr : p.eval (a K j) = 0 := (originalOrderedABranchRead_polynomial K j p).symm.trans h0
  obtain ⟨v,hv⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hI : f K p ∈ q.asIdeal := by
    rw [hv,map_mul]
    exact (congrArg (fun z : SrcA K => z ∈ q.asIdeal) (mul_comm (f K v) (f K (l K j)))).mp
      (q.asIdeal.mul_mem_left (f K v) h)
  have hxI : x * k d.val ∈ q.asIdeal :=
    (congrArg (fun z : SrcA K => z ∈ q.asIdeal) (hm.trans hpn.symm)).mpr hI
  have hU : IsUnit (k d.val) := IsLocalization.map_units (SrcA K) d
  apply (q.asIdeal.unit_mul_mem_iff_mem hU).mp
  exact (congrArg (fun z : SrcA K => z ∈ q.asIdeal) (mul_comm x (k d.val))).mp hxI

private theorem actualBranchKernel_isMaximal (j : ActualE0BranchIndex) :
    (E K j).ker.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun x => ⟨algebraMap K (SrcA K) x,
    AlgHom.commutes (originalOrderedABranchRead K j) x⟩

theorem originalCobleActualGammaA_conductor_support_exact (q : PrimeSpectrum (SrcA K)) :
    f K (P K) ∈ q.asIdeal ↔ ∃ j : ActualE0BranchIndex, q = originalCobleActualABranchPrime K j := by
  classical
  have hP : f K (P K) = ∏ j : ActualE0BranchIndex, f K (l K j) := by
    change f K (∏ j : ActualE0BranchIndex, l K j) = _
    exact map_prod (f K) _ _
  constructor
  · intro h
    let _ : q.asIdeal.IsPrime := q.isPrime
    have hI : q.asIdeal.IsPrime := inferInstance
    obtain ⟨j,_,hj⟩ := Ideal.IsPrime.prod_mem_iff.mp ((congrArg (fun x : SrcA K => x ∈ q.asIdeal) hP).mp h)
    refine ⟨j,PrimeSpectrum.ext ?_⟩
    exact ((actualBranchKernel_isMaximal K j).eq_of_le hI.ne_top
      (actualBranchKernel_le_of_factor_mem K j q hj)).symm
  · rintro ⟨j,rfl⟩
    change f K (P K) ∈ (E K j).ker
    let _ : (E K j).ker.IsPrime := RingHom.ker_isPrime _
    have hz : E K j (f K (l K j)) = 0 := by
      exact (originalOrderedABranchRead_polynomial K j (l K j)).trans
        (by simp only [l,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_self])
    apply (congrArg (fun x : SrcA K => x ∈ (E K j).ker) hP).mpr
    exact Ideal.IsPrime.prod_mem_iff.mpr ⟨j,Finset.mem_univ j,RingHom.mem_ker.mpr hz⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
