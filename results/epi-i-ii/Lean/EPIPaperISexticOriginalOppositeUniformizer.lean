import EPIPaperISexticOriginalOppositeParity
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Taylor

/-! §13.4: the two true, simple denominator factors on the same
marked original base. Here the polynomial variable is w = ψ-a. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private theorem actual_opposite_nonzero (e : EPI.Sextic.Sample.Contact) :
    let P := EPI.Roster.product (originalSexticOppositeContact K)
    let a := originalSexticOppositeContact K e
    P.eval (-a) ≠ 0 ∧ P.derivative.eval a ≠ 0 := by
  let φ := EPI.Roster.embed K
  let a := originalSexticOppositeContact K e
  let P := EPI.Roster.product (originalSexticOppositeContact K)
  have hden : φ (EPI.Roster.den EPI.Roster.point e) ≠ 0 :=
    (((EPI.Roster.unit_iff).mpr (EPI.Roster.den_nz e)).map φ).ne_zero
  have hslope : φ (EPI.Roster.slope EPI.Roster.point e) ≠ 0 :=
    (((EPI.Roster.unit_iff).mpr (EPI.Roster.slope_nz e)).map φ).ne_zero
  change P.eval (-a) ≠ 0 ∧ P.derivative.eval a ≠ 0
  constructor
  · rw [EPI.Roster.map_den] at hden
    exact hden
  · rw [EPI.Roster.map_slope] at hslope
    have h : 2*a*P.derivative.eval a ≠ 0 := hslope
    intro he
    exact h (by rw [he, mul_zero])

/-- The actual base parameter z-a² is w times a polynomial of
nonzero constant term under z=(a+w)². -/
theorem originalSexticOppositeBaseUniformizer (e : EPI.Sextic.Sample.Contact) :
    let a := originalSexticOppositeContact K e
    (X+C a)^2-C (a^2) = X*(X+C (2*a)) ∧
      ((X : K[X])+C (2*a)).eval 0 ≠ 0 := by
  let a := originalSexticOppositeContact K e
  have ha : a ≠ 0 := (originalSexticOppositeSquareFibers K).2 e
  change (X+C a)^2-C (a^2) = X*(X+C (2*a)) ∧
    ((X : K[X])+C (2*a)).eval 0 ≠ 0
  constructor
  · rw [map_pow, show C (2*a) = (2 : K[X])*C a by rw [Polynomial.C_mul, Polynomial.C_ofNat]]
    ring
  · simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      using mul_ne_zero (by norm_num : (2 : K) ≠ 0) ha

/-- Under the actual local substitution, P₂ has one factor w and
the remaining factor has the exact constant P′(a)P(−a). -/
theorem originalSexticOppositeP2Uniformizer (e : EPI.Sextic.Sample.Contact) :
    let a := originalSexticOppositeContact K e
    let P := EPI.Roster.product (originalSexticOppositeContact K)
    let Q := (Polynomial.taylor a P).divX * P.comp (-(X+C a))
    (originalSexticSquaredBranchProduct K).comp ((X+C a)^2) = X*Q ∧
      Q.eval 0 = P.derivative.eval a * P.eval (-a) ∧ Q.eval 0 ≠ 0 := by
  let a := originalSexticOppositeContact K e
  let P := EPI.Roster.product (originalSexticOppositeContact K)
  let T := X+C a
  let U := (Polynomial.taylor a P).divX
  let W := P.comp (-T)
  have hdiv : X-C a ∣ P := by
    change X-C a ∣ Finset.univ.prod (fun i : EPI.Sextic.Sample.Contact => X-C (originalSexticOppositeContact K i))
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ e)
  have ha : P.eval a = 0 :=
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdiv (by simp)
  have hU : X*U = Polynomial.taylor a P := by
    exact (mul_comm X U).trans (by simpa only [Polynomial.taylor_coeff_zero, ha, map_zero, add_zero]
      using Polynomial.divX_mul_X_add (Polynomial.taylor a P))
  have hPC : (originalSexticSquaredBranchProduct K).comp (T^2) = P.comp T * W := by
    have h := congrArg (fun p : K[X] => p.comp T) (originalSexticSquaredBranchProduct_comp K)
    change ((originalSexticSquaredBranchProduct K).comp (X^2)).comp T =
      (P * P.comp (-X)).comp T at h
    simpa only [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.neg_comp] using h
  have hU₀ : U.eval 0 = P.derivative.eval a := by
    have h₀ : U.eval 0 = U.coeff 0 := by
      simpa only [Polynomial.taylor_zero] using (Polynomial.taylor_coeff_zero (0 : K) U).symm
    rw [h₀]
    change ((Polynomial.taylor a P).divX).coeff 0 = _
    exact ((Polynomial.coeff_divX).trans (Polynomial.taylor_coeff_one a P))
  have hW₀ : W.eval 0 = P.eval (-a) := by
    change (P.comp (-(X+C a))).eval 0 = _
    simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, zero_add]
  have hQ₀ : (U*W).eval 0 = P.derivative.eval a * P.eval (-a) := by
    rw [Polynomial.eval_mul, hU₀, hW₀]
  obtain ⟨hd,hs⟩ := actual_opposite_nonzero K e
  change (originalSexticSquaredBranchProduct K).comp (T^2) = X*(U*W) ∧
    (U*W).eval 0 = P.derivative.eval a * P.eval (-a) ∧ (U*W).eval 0 ≠ 0
  refine ⟨?_,hQ₀,?_⟩
  · exact hPC.trans ((congrArg (fun p : K[X] => p * W) hU.symm).trans (mul_assoc X U W))
  · rw [hQ₀]
    exact mul_ne_zero hs hd

end EPIPaperISexticProj.E0AlgebraicSpecialization
