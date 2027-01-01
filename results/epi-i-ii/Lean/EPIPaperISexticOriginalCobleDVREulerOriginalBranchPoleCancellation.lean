import EPIPaperISexticOriginalCobleDVREulerActualBranchDirectionalJet
import Mathlib.Algebra.Polynomial.Div

/-! Remove the simple pole in a representation of the actual normalized
Euler expression at one of the real 20 parameters. The exact residue is
p'(a)/(d(a) P'(a)^2). The output has a denominator still invertible at the
same branch, hence can be used by the actual open/germ extension. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial
open scoped Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (j : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K j
private abbrev P := originalCobleEulerAllBranchPolynomial K

private theorem originalEulerBranchPolynomial_eval_root (j : ActualE0BranchIndex) :
    (P K).eval (a K j) = 0 := by
  classical
  let f := fun i => Polynomial.X - Polynomial.C (a K i)
  have h : P K = (f j) * ∏ i ∈ Finset.univ.erase j, f i :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)).symm
  rw [h,Polynomial.eval_mul]
  simp only [f,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_self,zero_mul]

omit [CharZero K] [IsAlgClosed K] in
private theorem originalEuler_poly_divide_derivative
    (p : K[X]) (z : K) (h : p.eval z = 0) :
    ∃ p₀ : K[X], p = (Polynomial.X - Polynomial.C z) * p₀ ∧
      p₀.eval z = p.derivative.eval z := by
  have hdvd : (Polynomial.X - Polynomial.C z) ∣ p := Polynomial.dvd_iff_isRoot.mpr h
  obtain ⟨p₀,hp⟩ := hdvd
  refine ⟨p₀,hp,?_⟩
  rw [hp,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_mul,Polynomial.derivative_X_sub_C,Polynomial.eval_one,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_self,one_mul,zero_mul,add_zero]

theorem originalCobleEulerOriginalBranchPole_cancel {L : Type u} [Field L]
    (ι : K[X] →+* L) (hι : Function.Injective ι)
    (j : ActualE0BranchIndex) (p d : K[X])
    (hp : p.eval (a K j) = 0) (hd : d.eval (a K j) ≠ 0) :
    let z := a K j
    let χ := p.derivative.eval z / (d.eval z * ((P K).derivative.eval z)^2)
    ∃ N D : K[X], D.eval z ≠ 0 ∧
      ι p / ι (d * (P K)^2) - ι (Polynomial.C χ) / ι (Polynomial.X - Polynomial.C z) =
        ι N / ι D := by
  let z := a K j
  let X₀ := Polynomial.X - Polynomial.C z
  obtain ⟨p₀,hp₀,hdp₀⟩ := originalEuler_poly_divide_derivative K p z hp
  obtain ⟨P₀,hP₀,hdP₀⟩ := originalEuler_poly_divide_derivative K (P K) z
    (originalEulerBranchPolynomial_eval_root K j)
  let D := d * P₀^2
  let χ := p.derivative.eval z / (d.eval z * ((P K).derivative.eval z)^2)
  have hD : D.eval z = d.eval z * ((P K).derivative.eval z)^2 := by
    rw [show D = d * P₀^2 from rfl,Polynomial.eval_mul,Polynomial.eval_pow,hdP₀]
  have hd₀ : D.eval z ≠ 0 :=
    fun h => (mul_ne_zero hd (pow_ne_zero 2
      (originalCobleEulerAllBranchPolynomial_derivative_eval_ne_zero K j))) (hD.symm.trans h)
  have hcancel : (p₀ - Polynomial.C χ * D).eval z = 0 := by
    rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,hdp₀]
    have hχ : χ * D.eval z = p.derivative.eval z := by
      change (p.derivative.eval z / (d.eval z * ((P K).derivative.eval z)^2)) * D.eval z = _
      rw [← hD]
      exact div_mul_cancel₀ _ hd₀
    rw [hχ,sub_self]
  obtain ⟨N,hN⟩ := (Polynomial.dvd_iff_isRoot.mpr hcancel :
    X₀ ∣ p₀ - Polynomial.C χ * D)
  have hN' : ι p₀ - ι (Polynomial.C χ) * ι D = ι X₀ * ι N :=
    ((map_sub ι p₀ _).trans (congrArg (fun y => ι p₀-y) (map_mul ι _ _))).symm.trans
      ((congrArg (fun z : K[X] => ι z) hN).trans (map_mul ι _ _))
  have hXpoly : X₀ ≠ 0 := Polynomial.X_sub_C_ne_zero z
  have hX : ι X₀ ≠ 0 := fun h => hXpoly (hι (h.trans (map_zero ι).symm))
  have hDpoly : D ≠ 0 := fun h =>
    hd₀ ((congrArg (fun y : K[X] => y.eval z) h).trans Polynomial.eval_zero)
  have hDF : ι D ≠ 0 := fun h => hDpoly (hι (h.trans (map_zero ι).symm))
  have hden : ι (d * (P K)^2) = (ι X₀)^2 * ι D := by
    rw [show P K = X₀*P₀ from hP₀]
    change ι (d * (X₀*P₀)^2) = (ι X₀)^2 * ι (d * P₀^2)
    simp only [map_mul,map_pow,mul_pow]
    ring
  have hnum : ι p = ι X₀ * ι p₀ :=
    (congrArg (fun y : K[X] => ι y) hp₀).trans (map_mul ι _ _)
  refine ⟨N,D,hd₀,?_⟩
  change ι p / ι (d * (P K)^2) - ι (Polynomial.C χ) / ι X₀ = _
  rw [hnum,hden]
  calc
    _ = ι p₀ / (ι X₀ * ι D) - ι (Polynomial.C χ) / ι X₀ := by
      rw [pow_two,mul_assoc,mul_div_mul_left _ _ hX]
    _ = (ι p₀ - ι (Polynomial.C χ) * ι D) / (ι X₀ * ι D) := by
      rw [sub_div]
      congr 1
      exact (mul_div_mul_left (ι (Polynomial.C χ)) (ι X₀) hDF).symm.trans
        (congrArg₂ (· / ·) (mul_comm _ _) (mul_comm _ _))
    _ = (ι X₀ * ι N) / (ι X₀ * ι D) := congrArg (fun y : L => y / (ι X₀ * ι D)) hN'
    _ = _ := mul_div_mul_left _ _ hX

end EPIPaperISexticProj.E0AlgebraicSpecialization
