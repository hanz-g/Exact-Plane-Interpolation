import EPI.CobleSextic

/-! The ten marked points admit no irreducible affine plane equation whose actual degree and orders form a root. Neither rationality nor a prior adjunction or normalization theorem is assumed. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {p : K × K} {f g : R K} {m n : ℕ}

open Image
variable {F : H 3 K} {x : Point K}

theorem residual_simple_affine [CharZero K] (e : FieldOfDefinition →+* K)
    (a : Equation (point e) F) : ∃ p, ExactOrder p (affine F) 1 := by
  let Q := residualPoint (point e) 0
  let p := (Q 1/Q 0,Q 2/Q 0)
  have u : Q 0 ≠ 0 := residual_chart e
  have l : Q = Q 0 • planePoint p := by
    funext i
    fin_cases i <;> simp [p,planePoint,mul_div_cancel₀ _ u]
  have s := point_solves e
  have o := opens e
  have t : eval Q F = 0 := by
    unfold Q residualPoint
    rw [← pull_at,a.vanishes,map_zero]
  have z := residual_away o s 0
  refine ⟨p,mem_one.mpr ?_,?_⟩
  · rw [affine_value]
    rw [l,a.degree.eval_smul] at t
    exact (mul_eq_zero.mp t).resolve_left (pow_ne_zero _ u)
  intro h
  have c := (proj_two a.degree).mp h
  obtain ⟨i,b⟩ := (a.singular_iff o s).mp c
  exact z ⟨i,(Parallel.of_scale l).trans (by
    intro y
    exact one_ne_zero (congrFun y 0 : (1:K) = 0)) b⟩

theorem sample_section [CharZero K] (e : FieldOfDefinition →+* K)
    (a : Equation (point e) F) : SimpleSection (site (point e)) (affine F) :=
  ⟨sextic_sections e a,residual_simple_affine e a⟩

theorem unnodal [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    {a : Div} (u : Actual (site (point e)) a f) (r : Root a) : ¬Prime f := by
  obtain ⟨_,t⟩ := sextic (opens e) (point_solves e)
  exact exclude_prime e (sample_section e t) u r

theorem no_irreducible_root [CharZero K] [IsAlgClosed K] {a : Div}
    (u : Actual (site (marked K)) a f) (r : Root a) : ¬Irreducible f :=
  fun h => unnodal (embed K) u r h.prime

theorem complex_unnodal {a : Div} {f : R ℂ} (u : Actual (site (marked ℂ)) a f)
    (r : Root a) : ¬Irreducible f := no_irreducible_root u r

end
end EPI.Incidence.Coble
