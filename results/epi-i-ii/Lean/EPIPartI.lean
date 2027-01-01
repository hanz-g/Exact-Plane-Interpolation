import EPIPaperIVeryGeneral
import EPIPaperIExplicitResults

/-!
# EPI I for every configuration with simultaneous minimum dimensions

The hypothesis compares homogeneous systems with those at all ordered distinct
ten-tuples. This includes comparison tuples meeting X₀ = 0. The numerical
statements and the homogeneous inequalities are intrinsic. For the explicit
jet maps we give a common chart and prove the formulas for every such chart
X₀ + a X₁ + b X₂ = 1. Setting a = b = 0 recovers the standard chart.
-/
namespace EPI.Incidence.Coble.AlgebraicGerm.EqualRay
set_option autoImplicit false
open MvPolynomial EPI.I_II.Explicit EPI.I_II.Explicit.Minimum

/-- The simultaneous minimum locus is inhabited over the complex numbers. -/
theorem partI_exists : ∃ P, Minimal P := by
  let _ : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨p,h⟩ := EPI.Ten.very_general ℂ
  exact ⟨EPI.I_II.Explicit.Minimum.embed p,(veryGeneral_iff_minimal p).mp h⟩

/-- The original very-general condition and all simultaneous conclusions,
expressed entirely with Lean and Mathlib constants. The bridge is
`EPI.I_II.Explicit.Minimum.veryGeneral_iff_minimal` for affine configurations and
`EPI.I_II.Explicit.Minimum.minimal_iff_chart` for projective configurations. -/
theorem partI_minimum
    (P : Fin 10 → Projectivization ℂ (Fin 3 → ℂ)) :
    let I := fun p : Projectivization ℂ (Fin 3 → ℂ) =>
      Ideal.span (Set.range (fun jk : Fin 3 × Fin 3 =>
        C (p.rep jk.1) * X jk.2 - C (p.rep jk.2) * X jk.1))
    let H := fun (Q : Fin 10 → Projectivization ℂ (Fin 3 → ℂ)) (d : ℕ) (q : Fin 10 → ℕ) =>
      Module.finrank ℂ ↥(homogeneousSubmodule (Fin 3) ℂ d ⊓
        Submodule.restrictScalars ℂ (⨅ i, I (Q i) ^ q i : Ideal (MvPolynomial (Fin 3) ℂ)))
    (Function.Injective P ∧
      ∀ (d : ℕ) (q : Fin 10 → ℕ) (Q : Fin 10 → Projectivization ℂ (Fin 3 → ℂ)),
        Function.Injective Q → H P d q ≤ H Q d q) →
    let R := fun q : Fin 10 → ℕ => Real.sqrt (∑ i, (q i : ℝ)^2)
    let M := fun q : Fin 10 → ℕ => (∑ i, (q i : ℝ)) / 10
    let δ := fun w : Fin 10 → ℝ => Real.sqrt (∑ i, (w i - 1 / Real.sqrt 10)^2)
    let u := fun (q : Fin 10 → ℕ) i => (q i : ℝ) / R q
    let inRange := fun q => δ (u q) ≤ 0.000003 ∨ (δ (u q) ≤ 0.000425 ∧
      (500000 ≤ M q ∨ 1581139 ≤ R q ∨ ∃ t : ℕ, R q = (t : ℝ)))
    let ℓ := fun (a b : ℂ) (i : Fin 10) => (P i).rep 0 + a * (P i).rep 1 + b * (P i).rep 2
    (∀ d m : ℕ, H P d (fun _ => m) = (d+2).choose 2 - 10 * (m+1).choose 2) ∧
    (∀ q : Fin 10 → ℕ, (∀ i, 0 < q i) → inRange q → ∀ d : ℕ,
      H P d q = (d+2).choose 2 - ∑ i, (q i + 1).choose 2) ∧
    (∀ q : Fin 10 → ℕ, (∀ i, 0 < q i) → δ (u q) ≤ 0.000425 →
      1581139 ≤ R q → 500000 ≤ M q) ∧
    (∀ w : Fin 10 → ℝ, ∑ i, w i ^ 2 = 1 → δ w ≤ 0.000425 →
      (∀ i, 0 < w i) ∧
      ∀ (d : ℕ) (q : Fin 10 → ℕ) (F : MvPolynomial (Fin 3) ℂ),
        0 < d → F ≠ 0 → F.IsHomogeneous d → (∀ i, F ∈ I (P i) ^ q i) →
        (∑ i, w i * (q i : ℝ)) < (d : ℝ)) ∧
    (∃ a b : ℂ, ∀ i, ℓ a b i ≠ 0) ∧
    ∀ a b : ℂ, (∀ i, ℓ a b i ≠ 0) →
      let J := fun i : Fin 10 =>
        vanishingIdeal ℂ {fun j : Fin 2 => (P i).rep j.succ / ℓ a b i}
      let ev := aeval (![1 - C a * X 0 - C b * X 1, X 0, X 1] :
        Fin 3 → MvPolynomial (Fin 2) ℂ)
      (∀ d m : ℕ, (d+2).choose 2 = 10 * (m+1).choose 2 →
        ∃ e : ↥(homogeneousSubmodule (Fin 3) ℂ d) ≃ₗ[ℂ]
            (∀ i, MvPolynomial (Fin 2) ℂ ⧸ (J i ^ m)),
          ∀ F i, e F i = Ideal.Quotient.mk (J i ^ m) (ev F.val)) ∧
      (∀ q : Fin 10 → ℕ, (∀ i, 0 < q i) → inRange q → ∀ d : ℕ,
        ∃ e : ↥(homogeneousSubmodule (Fin 3) ℂ d) →ₗ[ℂ]
            (∀ i, MvPolynomial (Fin 2) ℂ ⧸ (J i ^ q i)),
          (∀ F i, e F i = Ideal.Quotient.mk (J i ^ q i) (ev F.val)) ∧
          (Function.Injective e ∨ Function.Surjective e)) ∧
      ∀ w : Fin 10 → ℝ, ∑ i, w i ^ 2 = 1 → δ w ≤ 0.000425 →
        ∀ (f : MvPolynomial (Fin 2) ℂ) (q : Fin 10 → ℕ),
          f ≠ 0 → 0 < f.totalDegree → (∀ i, f ∈ J i ^ q i) →
          (∑ i, w i * (q i : ℝ)) < (f.totalDegree : ℝ) := by
  intro I H hp R M δ u inRange ℓ
  have hmin : Minimal P := hp
  obtain ⟨a,b,hx⟩ := has_chart P
  have g := (minimal_iff_chart P a b hx).mp hmin
  have nz (i : Fin 10) := (P i).rep_ne_zero
  refine ⟨?_, ?_, mean_for, ?_, ⟨a,b,hx⟩, ?_⟩
  · intro d m
    exact (rank_move a b nz (fun _ => m) d).trans (equal_for hx g d m)
  · intro q hq hr d
    exact (rank_move a b nz q d).trans (mixed_for hx g q hq hr d).1
  · intro w hw hd
    obtain ⟨hwpos, hhom, _⟩ := strict_for hx g w hw hd
    refine ⟨hwpos, ?_⟩
    intro d q F hdeg hn hF hord
    have hne : transport a b F ≠ 0 := fun he =>
      hn ((inverse a b F).symm.trans (by rw [he, map_zero]))
    exact hhom d q (transport a b F) hdeg hne (transport_hom a b hF)
      (fun i => transport_order a b (nz i) (hord i))
  intro c e hz J ev
  have hy : Fits P c e := hz
  have gy := (minimal_iff_chart P c e hy).mp hmin
  have same : (fun i => vanishingIdeal ℂ
      {fun j : Fin 2 => moved P c e i j.succ / moved P c e i 0}) = J := by
    funext i
    have coord : (fun j : Fin 2 => moved P c e i j.succ / moved P c e i 0) =
        fun j : Fin 2 => (P i).rep j.succ / ℓ c e i := by
      funext j
      fin_cases j <;> rfl
    rw [coord]
  have sq := square_for (x := moved P c e) gy
  have mixed := mixed_for hy gy
  have pos := strict_for hy gy
  rw [same] at sq mixed pos
  refine ⟨?_, ?_, ?_⟩
  · intro d m heq
    obtain ⟨L,hL⟩ := sq d m heq
    let T := formEquiv c e d
    refine ⟨T.trans L, fun F i => ?_⟩
    exact (hL (T F) i).trans (congrArg (Ideal.Quotient.mk (J i ^ m)) (affine_transport c e F.val))
  · intro q hq hr d
    obtain ⟨L,hL,hmax⟩ := (mixed q hq hr d).2
    let T := formEquiv c e d
    refine ⟨L.comp T.toLinearMap, fun F i => ?_, ?_⟩
    · exact (hL (T F) i).trans
        (congrArg (Ideal.Quotient.mk (J i ^ q i)) (affine_transport c e F.val))
    · exact hmax.imp (fun h => h.comp T.injective) (fun h => h.comp T.surjective)
  · intro w hw hd
    exact (pos w hw hd).2.2

end EPI.Incidence.Coble.AlgebraicGerm.EqualRay
