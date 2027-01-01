import EPICobleOppositeActualFormalSquareRoot
import EPIPaperISexticOriginalCobleOppositeParity
import Mathlib.RingTheory.PowerSeries.Inverse

/-! At each actual original mark a, in the actual completed local
z-parameter ζ, P(ψ) is ζ times a unit and P(-ψ) is a unit. This is
the precise local input to the weighting exchange in (13.5). -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open EPI.CobleOppositeActualFormalSquareRoot
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev a := originalCobleEulerAllBranchParameter K
private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev w : PowerSeries K := PowerSeries.X

theorem originalCobleOppositeBranchParameter_ne_zero (i : ActualE0BranchIndex) : a K i ≠ 0 :=
  EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i

omit [IsAlgClosed K] in
private theorem formalRoot_diff_is_uniformizer_unit (x : K) (hx : x ≠ 0) :
    ∃ e : PowerSeries K, IsUnit e ∧ formalRoot x - PowerSeries.C x = w K * e := by
  let p := formalRoot x - PowerSeries.C x
  have hC : PowerSeries.constantCoeff p = 0 := by
    simp only [p,map_sub,formalRoot_constant,PowerSeries.constantCoeff_C,sub_self]
  obtain ⟨e,he⟩ := PowerSeries.X_dvd_iff.mpr hC
  have hCoeff : PowerSeries.constantCoeff e = (2*x)⁻¹ := by
    have h := congrArg (PowerSeries.coeff 1) he
    have h₀ : PowerSeries.coeff 1 p = (2*x)⁻¹ := by
      change PowerSeries.coeff 1 (formalRoot x-PowerSeries.C x) = _
      rw [map_sub,formalRoot_linear,PowerSeries.coeff_C_of_ne_zero one_ne_zero,sub_zero]
    have h₁ : PowerSeries.coeff 1 (PowerSeries.X*e) = PowerSeries.constantCoeff e :=
      (PowerSeries.coeff_succ_X_mul 0 e).trans (PowerSeries.coeff_zero_eq_constantCoeff_apply e)
    exact h₁.symm.trans (h.symm.trans h₀)
  have h₂ : (2 : K) * x ≠ 0 := mul_ne_zero (by exact_mod_cast (show (2 : ℕ) ≠ 0 by decide)) hx
  exact ⟨e, PowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr (hCoeff.symm ▸ inv_ne_zero h₂)),he⟩

theorem originalCobleOppositeLocalBranchFactors (i : ActualE0BranchIndex) :
    let ψ := formalRoot (a K i)
    ψ^2 = PowerSeries.C ((a K i)^2)+w K ∧ PowerSeries.constantCoeff ψ = a K i ∧
      (∃ u : PowerSeries K, IsUnit u ∧ (P K).eval₂ PowerSeries.C ψ = w K * u) ∧
      IsUnit ((P K).eval₂ PowerSeries.C (-ψ)) := by
  classical
  let x := a K i
  let ψ := formalRoot x
  let f := fun j : ActualE0BranchIndex => Polynomial.X - Polynomial.C (a K j)
  let r : Polynomial K →+* PowerSeries K := Polynomial.eval₂RingHom PowerSeries.C ψ
  let r' : Polynomial K →+* PowerSeries K := Polynomial.eval₂RingHom PowerSeries.C (-ψ)
  have hx : x ≠ 0 := originalCobleOppositeBranchParameter_ne_zero K i
  have hc : PowerSeries.constantCoeff ψ = x := formalRoot_constant x
  obtain ⟨e,he,he'⟩ := formalRoot_diff_is_uniformizer_unit K x hx
  have hF (j : ActualE0BranchIndex) : r (f j) = ψ-PowerSeries.C (a K j) := by
    change (Polynomial.X-Polynomial.C (a K j)).eval₂ PowerSeries.C ψ = _
    rw [Polynomial.eval₂_sub,Polynomial.eval₂_X,Polynomial.eval₂_C]
  have hF' (j : ActualE0BranchIndex) : r' (f j) = -ψ-PowerSeries.C (a K j) := by
    change (Polynomial.X-Polynomial.C (a K j)).eval₂ PowerSeries.C (-ψ) = _
    rw [Polynomial.eval₂_sub,Polynomial.eval₂_X,Polynomial.eval₂_C]
  have hp : P K = f i * ∏ j ∈ Finset.univ.erase i, f j :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).symm
  let u := ∏ j ∈ Finset.univ.erase i, r (f j)
  have hU : IsUnit u := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    change IsUnit (PowerSeries.constantCoeff (∏ j ∈ Finset.univ.erase i, r (f j)))
    simp only [map_prod,hF,map_sub,hc,PowerSeries.constantCoeff_C]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun j hj =>
      sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj)
        ((twenty_squares K (congrArg (fun z : K => z^2) h)).symm))))
  have hA : r (P K) = w K * (e*u) := by
    rw [hp,map_mul,map_prod,hF i]
    change (ψ-PowerSeries.C x)*u = _
    rw [he',mul_assoc]
  have hOpp (j : ActualE0BranchIndex) : -x - a K j ≠ 0 := by
    intro h
    have h' : -x = a K j := sub_eq_zero.mp h
    have hz : x^2 = (a K j)^2 := (neg_sq x).symm.trans (congrArg (fun z : K => z^2) h')
    have hj : i = j := twenty_squares K (show (a K i)^2 = (a K j)^2 from hz)
    subst j
    have h₂ : (2 : K) * x ≠ 0 := mul_ne_zero (by exact_mod_cast (show (2 : ℕ) ≠ 0 by decide)) hx
    apply h₂
    calc
      2*x = x+x := two_mul x
      _ = (-x)+x := congrArg (fun q : K => q+x) h'.symm
      _ = 0 := neg_add_cancel x
  have hB : IsUnit (r' (P K)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    change IsUnit (PowerSeries.constantCoeff (r' (∏ j : ActualE0BranchIndex, f j)))
    simp only [map_prod,hF',map_sub,map_neg,hc,PowerSeries.constantCoeff_C]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun j _ => hOpp j))
  exact ⟨formalRoot_square x hx,hc,⟨e*u,he.mul hU,hA⟩,hB⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
