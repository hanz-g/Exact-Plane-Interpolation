import EPIPaperISexticAllChartsRecurrence
import Mathlib.RingTheory.Finiteness.Basic

/-! Paper I §13.6: eleven actual homogeneous numerator generators for each literal
coordinate ring, in particular B and C. No global scheme assertion. -/
noncomputable section
open AlgebraicGeometry HomogeneousLocalization
open scoped BigOperators

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type*) [Field K]

abbrev SmallSexticMonomial :=
  {e : Fin 7 × Fin 9 // ((e.1 : ℕ)+(e.2 : ℕ)) % 6 = 0}

theorem smallSexticMonomial_card : Fintype.card SmallSexticMonomial = 11 := by
  decide

def smallA (e : SmallSexticMonomial) : ℕ := e.val.1
def smallB (e : SmallSexticMonomial) : ℕ := e.val.2
def smallN (e : SmallSexticMonomial) : ℕ := (smallA e + smallB e) / 6

theorem smallHomogeneous (e : SmallSexticMonomial) :
    smallA e + smallB e = 6 * smallN e := by
  have h := e.property
  change (smallA e+smallB e) % 6 = 0 at h
  unfold smallN
  omega

def smallGenerator (i : Fin 3) (e : SmallSexticMonomial) : FormChart K i :=
  sixMonomialFrac K i (smallN e) (smallA e) (smallB e) (smallHomogeneous e)

def smallSpan (i : Fin 3) :
    letI : Algebra (PlaneChart K i) (FormChart K i) := (literalPullback K i).toAlgebra
    Submodule (PlaneChart K i) (FormChart K i) := by
  let : Algebra (PlaneChart K i) (FormChart K i) := (literalPullback K i).toAlgebra
  exact Submodule.span _ (Set.range (smallGenerator K i))

theorem literalPullback_coeff_exact (i : Fin 3) (c : K) :
    literalPullback K i (algebraMap K (PlaneChart K i) c) = algebraMap K (FormChart K i) c := by
  change Away.lift (planeGrade K) (literalPolynomial K i) (literalUnit K i)
      (algebraMap (MvPolynomial.homogeneousSubmodule (Fin 3) K 0) (PlaneChart K i)
        (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 3) K 0) c)) =
    algebraMap K (FormChart K i) c
  rw [Away.lift_algebraMap, SetLike.GradeZero.coe_algebraMap]
  exact MvPolynomial.eval₂Hom_C _ _ _

theorem smallSpan_ratio_mul (i j : Fin 3) {x : FormChart K i}
    (hx : x ∈ smallSpan K i) :
    literalPullback K i (literalTargetRatio K i j) * x ∈ smallSpan K i := by
  let : Algebra (PlaneChart K i) (FormChart K i) := (literalPullback K i).toAlgebra
  simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using
    (smallSpan K i).smul_mem (literalTargetRatio K i j) hx

theorem smallSpan_base_smul (i : Fin 3) (c : K) {x : FormChart K i}
    (hx : x ∈ smallSpan K i) : c • x ∈ smallSpan K i := by
  let : Algebra (PlaneChart K i) (FormChart K i) := (literalPullback K i).toAlgebra
  have hTarget : (algebraMap K (PlaneChart K i) c) • x =
      literalPullback K i (algebraMap K (PlaneChart K i) c) * x :=
    Algebra.smul_def (algebraMap K (PlaneChart K i) c) x
  have hBase : c • x = (algebraMap K (FormChart K i) c) * x :=
    Algebra.smul_def c x
  have hScalar : (algebraMap K (PlaneChart K i) c) • x = c • x :=
    Eq.trans hTarget
      (Eq.trans (congrArg (fun z : FormChart K i => z * x) (literalPullback_coeff_exact K i c))
        (Eq.symm hBase))
  exact hScalar ▸ (smallSpan K i).smul_mem (algebraMap K (PlaneChart K i) c) hx

theorem bounded_monomial_mem (i : Fin 3) (n a b : ℕ) (h : a+b=6*n)
    (ha : a < 7) (hb : b < 9) : sixMonomialFrac K i n a b h ∈ smallSpan K i := by
  let : Algebra (PlaneChart K i) (FormChart K i) := (literalPullback K i).toAlgebra
  let e : SmallSexticMonomial := ⟨(⟨a,ha⟩,⟨b,hb⟩), by
    change (a+b)%6=0
    omega⟩
  have hn : smallN e = n := by
    change (a+b)/6=n
    omega
  refine Submodule.subset_span ?_
  refine ⟨e, ?_⟩
  have hHom : a+b = 6 * smallN e := smallHomogeneous e
  have hd : (⟨smallN e, hHom⟩ : {d : ℕ // a+b = 6*d}) = ⟨n, h⟩ := Subtype.ext hn
  exact congrArg (fun d : {d : ℕ // a+b = 6*d} => sixMonomialFrac K i d.1 a b d.2) hd

theorem monomial_mem_smallSpan (i : Fin 3) (n a b : ℕ) (h : a+b=6*n) :
    sixMonomialFrac K i n a b h ∈ smallSpan K i := by
  let : Algebra (PlaneChart K i) (FormChart K i) := (literalPullback K i).toAlgebra
  revert a b
  induction n with
  | zero =>
    intro a b h
    exact bounded_monomial_mem K i 0 a b h (by omega) (by omega)
  | succ n ih =>
    intro a b h
    by_cases ha : a < 7
    · by_cases hb : b < 9
      · exact bounded_monomial_mem K i (n+1) a b h ha hb
      · obtain ⟨b₀, h₀⟩ := Nat.exists_eq_add_of_le (show 9 ≤ b by omega)
        have hb₀ : b = b₀ + 9 := by omega
        clear h₀
        subst b
        rw [sixMonomialFrac_Z_reduce]
        exact (smallSpan K i).sub_mem
          (smallSpan_ratio_mul K i 2 (ih a (b₀+3) (by omega)))
          (smallSpan_ratio_mul K i 0
            (smallSpan_base_smul K i 89 (ih (a+3) b₀ (by omega))))
    · obtain ⟨a₀, h₀⟩ := Nat.exists_eq_add_of_le (show 7 ≤ a by omega)
      have ha₀ : a = a₀ + 7 := by omega
      clear h₀
      subst a
      rw [sixMonomialFrac_X_reduce]
      exact (smallSpan K i).sub_mem
        (smallSpan_ratio_mul K i 1 (ih (a₀+1) b (by omega)))
        (smallSpan_ratio_mul K i 0 (ih a₀ (b+1) (by omega)))

theorem homogeneous_support_degrees (n : ℕ) (p : Poly K)
    (hp : p ∈ sixNumerator K n) (e : Fin 2 →₀ ℕ) (he : e ∈ p.support) :
    e 0 + e 1 = 6*n := by
  have h : p.IsHomogeneous (6*n) := by
    have hp₀ := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hp
    change p.IsHomogeneous (n • (6 : ℕ)) at hp₀
    change p.IsHomogeneous (n * (6 : ℕ)) at hp₀
    exact (Nat.mul_comm n 6) ▸ hp₀
  have hdeg : e.degree = 6*n :=
    Eq.trans (Finsupp.degree_apply e) (h.degree_eq_sum_deg_support he).symm
  simpa only [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hdeg

theorem monomial_two_smul (c : K) (e : Fin 2 →₀ ℕ) :
    MvPolynomial.monomial e c = c • sixMonomial K (e 0) (e 1) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [sixMonomial, coordX, coordZ, Algebra.smul_def, MvPolynomial.algebraMap_eq]

theorem every_fraction_mem_smallSpan (i : Fin 3) (x : FormChart K i) : x ∈ smallSpan K i := by
  classical
  let : Algebra (PlaneChart K i) (FormChart K i) := (literalPullback K i).toAlgebra
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (grade K) (forms_grade K i) x
  let P : sixNumerator K n := ⟨p,hp⟩
  let M : ↑p.support → sixNumerator K n := fun e =>
    ⟨MvPolynomial.monomial e.1 (p.coeff e.1), by
      rw [monomial_two_smul]
      exact (sixNumerator K n).smul_mem _ (sixMonomial_grade K n _ _
        (homogeneous_support_degrees K n p hp e.1 e.property))⟩
  have hsum : (∑ e ∈ p.support.attach, M e) = P := by
    apply Subtype.ext
    change ((↑(∑ e ∈ p.support.attach, M e) : Poly K)) = p
    rw [Submodule.coe_sum]
    change (∑ e ∈ p.support.attach, MvPolynomial.monomial e.1 (p.coeff e.1)) = p
    exact Eq.trans (Finset.sum_attach p.support
      (fun e : Fin 2 →₀ ℕ => MvPolynomial.monomial e (p.coeff e)))
      (MvPolynomial.support_sum_monomial_coeff p)
  let L := Away.mkLinearMap (𝒜 := grade K) (forms_grade K i) n
  change L P ∈ smallSpan K i
  rw [← hsum, map_sum]
  apply (smallSpan K i).sum_mem
  intro e _
  change sixFrac K i n (MvPolynomial.monomial e.1 (p.coeff e.1)) (M e).property ∈ smallSpan K i
  have he := homogeneous_support_degrees K n p hp e.1 e.property
  let m := sixMonomial K (e.1 0) (e.1 1)
  have hm := sixMonomial_grade K n (e.1 0) (e.1 1) he
  have hc : p.coeff e.1 • m ∈ sixNumerator K n := (sixNumerator K n).smul_mem _ hm
  have hr : sixFrac K i n (MvPolynomial.monomial e.1 (p.coeff e.1)) (M e).property =
      sixFrac K i n (p.coeff e.1 • m) hc := by
    congr 1
    exact monomial_two_smul K (p.coeff e.1) e.1
  rw [hr, sixFrac_smul K i n (p.coeff e.1) hm hc]
  exact smallSpan_base_smul K i _ (monomial_mem_smallSpan K i n _ _ he)

theorem literal_chart_eleven_span (i : Fin 3) :
    letI : Algebra (PlaneChart K i) (FormChart K i) := (literalPullback K i).toAlgebra
    Submodule.span (PlaneChart K i) (Set.range (smallGenerator K i)) = ⊤ := by
  let : Algebra (PlaneChart K i) (FormChart K i) := (literalPullback K i).toAlgebra
  change smallSpan K i = ⊤
  exact top_unique fun x _ => every_fraction_mem_smallSpan K i x

theorem literal_chart_ring_finite (i : Fin 3) :
    letI : Algebra (PlaneChart K i) (FormChart K i) := (literalPullback K i).toAlgebra
    Module.Finite (PlaneChart K i) (FormChart K i) := by
  let : Algebra (PlaneChart K i) (FormChart K i) := (literalPullback K i).toAlgebra
  have hspan : Submodule.span (PlaneChart K i) (Set.range (smallGenerator K i)) = ⊤ :=
    literal_chart_eleven_span K i
  have hfg : (Submodule.span (PlaneChart K i) (Set.range (smallGenerator K i))).FG :=
    Submodule.fg_span (Set.finite_range _)
  exact ⟨hspan ▸ hfg⟩

end EPIPaperISexticProj
