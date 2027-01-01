import EPIPaperISexticOriginalVeroneseGradedKernel
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! The actual original substitution has codimension ten in all tested Veronese pieces of
degrees ≥6. This is a finite-dimensional statement for a cofinal family; it is not a
sheaf-cohomology or δ computation. -/
noncomputable section
namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u v
variable (K : Type u) [Field K]

private def literalExponentSym (σ : Type v) [DecidableEq σ] (n : ℕ) :
    {d : σ →₀ ℕ // d.degree = n} ≃ Sym σ n where
  toFun d := ⟨Finsupp.toMultiset d.1, (Finsupp.card_toMultiset d.1).trans
    ((Finsupp.degree_apply d.1).symm.trans d.2)⟩
  invFun s := ⟨(s : Multiset σ).toFinsupp, (Finsupp.degree_apply _).trans
    ((Multiset.toFinsupp_sum_eq (s : Multiset σ)).trans s.2)⟩
  left_inv d := Subtype.ext (Finsupp.toMultiset_toFinsupp d.1)
  right_inv s := Subtype.ext (Multiset.toFinsupp_toMultiset (s : Multiset σ))

theorem literalHomogeneousFinrank (σ : Type v) [Fintype σ] (n : ℕ) :
    Module.finrank K ↥(MvPolynomial.homogeneousSubmodule σ K n) =
      (Fintype.card σ + n - 1).choose n := by
  classical
  let e := literalExponentSym σ n
  let _ : Fintype {d : σ →₀ ℕ // d.degree = n} := Fintype.ofEquiv (Sym σ n) e.symm
  have hb : MvPolynomial.homogeneousSubmodule σ K n =
      MvPolynomial.restrictSupport K {d : σ →₀ ℕ | d.degree = n} :=
    MvPolynomial.homogeneousSubmodule_eq_finsupp_supported σ K n
  rw [hb]
  exact (Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport K
    {d : σ →₀ ℕ | d.degree = n})).trans
      ((Fintype.card_congr e).trans (Sym.card_sym_eq_choose n))

theorem literalPlaneGrade_finrank (n : ℕ) :
    Module.finrank K ↥(planeGrade K n) = (n+2).choose 2 := by
  change Module.finrank K ↥(MvPolynomial.homogeneousSubmodule (Fin 3) K n) = _
  rw [literalHomogeneousFinrank, Fintype.card_fin]
  have h : 3+n-1 = n+2 := by omega
  rw [h, Nat.choose_symm_add]

theorem literalSourceGrade_finrank (n : ℕ) :
    Module.finrank K ↥(grade K n) = n+1 := by
  change Module.finrank K ↥(MvPolynomial.homogeneousSubmodule (Fin 2) K n) = _
  rw [literalHomogeneousFinrank, Fintype.card_fin]
  have h : 2+n-1 = n+1 := by omega
  rw [h, Nat.choose_symm_add, Nat.choose_one_right]

private theorem literalDegreeSix_choose_gap (n : ℕ) :
    (n+8).choose 2 = (n+2).choose 2 + (6*n+27) := by
  have h (m : ℕ) : (m+1).choose 2 = m + m.choose 2 := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_succ m 1
  have h₀ : (n+3).choose 2 = (n+2) + (n+2).choose 2 := h (n+2)
  have h₁ : (n+4).choose 2 = (n+3) + (n+3).choose 2 := h (n+3)
  have h₂ : (n+5).choose 2 = (n+4) + (n+4).choose 2 := h (n+4)
  have h₃ : (n+6).choose 2 = (n+5) + (n+5).choose 2 := h (n+5)
  have h₄ : (n+7).choose 2 = (n+6) + (n+6).choose 2 := h (n+6)
  have h₅ : (n+8).choose 2 = (n+7) + (n+7).choose 2 := h (n+7)
  omega

theorem literalSexticSubstitutionOnGrade_finrank_range [CharZero K] (n : ℕ) :
    Module.finrank K ↥(literalSexticSubstitutionOnGrade K (n+6)).range = 6*n+27 := by
  let f := literalSexticSubstitutionOnGrade K (n+6)
  let m := literalSexticImplicitEquationMulOnGrade K n
  let _ : Module.Finite K ↥(planeGrade K (n+6)) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 3) K (n+6))
  have ke : f.ker = m.range := literalSexticSubstitutionOnGrade_ker_eq_mul_range K n
  have e : ↥(planeGrade K n) ≃ₗ[K] m.range :=
    LinearEquiv.ofBijective m.rangeRestrict
      ⟨fun _ _ h => literalSexticImplicitEquationMulOnGrade_injective K n (congrArg Subtype.val h),
        fun y => by
          obtain ⟨x, hx⟩ := LinearMap.mem_range.mp y.property
          exact ⟨x, Subtype.ext hx⟩⟩
  have hk : Module.finrank K ↥f.ker = (n+2).choose 2 := by
    rw [ke, ← e.finrank_eq]
    exact literalPlaneGrade_finrank K n
  have h := f.ker.finrank_quotient_add_finrank
  have hq := f.quotKerEquivRange.finrank_eq
  rw [hq, hk, literalPlaneGrade_finrank] at h
  have hidx : n+6+2 = n+8 := by omega
  have hg : (n+6+2).choose 2 = (n+2).choose 2 + (6*n+27) :=
    (congrArg (fun j : ℕ => j.choose 2) hidx).trans (literalDegreeSix_choose_gap n)
  change Module.finrank K ↥f.range + (n+2).choose 2 = (n+6+2).choose 2 at h
  rw [hg, Nat.add_comm ((n+2).choose 2) (6*n+27)] at h
  exact Nat.add_right_cancel h

theorem literalSexticSubstitutionOnGrade_codimension_ten [CharZero K] (n : ℕ) :
    Module.finrank K (↥(grade K (6*(n+6))) ⧸
      (literalSexticSubstitutionOnGrade K (n+6)).range) = 10 := by
  let _ : Module.Finite K ↥(grade K (6*(n+6))) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 2) K (6*(n+6)))
  have h := (literalSexticSubstitutionOnGrade K (n+6)).range.finrank_quotient_add_finrank
  rw [literalSexticSubstitutionOnGrade_finrank_range, literalSourceGrade_finrank] at h
  omega

end EPIPaperISexticProj
