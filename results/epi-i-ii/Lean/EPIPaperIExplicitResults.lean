import EPIPaperIExplicitForms
import EPIPaperICommonMain094

/-! Paper I. Proofs on the common projective locus. -/
namespace EPI.I_II.Explicit
noncomputable section
set_option autoImplicit false
open MvPolynomial BiranII EPIOneMarkedRees EPI.PolynomialJet
open EPI.Incidence.Coble EPI.Incidence.Coble.GeometricNef
open EPI.Incidence.Coble.TwoWeights.Applications EPI.Mixed.Effective
open EPI.CobleOriginalPlaneExactSquareEvaluation

def equalConclusion (x : Fin 10 → Fin 3 → ℂ) : Prop :=
  let I := fun i => homogeneousPointIdeal (x i)
  ∀ d m : ℕ,
    Module.finrank ℂ ↥(homogeneousSubmodule (Fin 3) ℂ d ⊓
      Submodule.restrictScalars ℂ (⨅ i, I i ^ m : Ideal (MvPolynomial (Fin 3) ℂ))) =
        (d+2).choose 2 - 10 * (m+1).choose 2

def squareConclusion (J : Fin 10 → Ideal (MvPolynomial (Fin 2) ℂ)) : Prop :=
  ∀ d m : ℕ, (d+2).choose 2 = 10 * (m+1).choose 2 →
    ∃ e : ↥(homogeneousSubmodule (Fin 3) ℂ d) ≃ₗ[ℂ]
        (∀ i, MvPolynomial (Fin 2) ℂ ⧸ (J i ^ m)),
      ∀ F i, e F i = Ideal.Quotient.mk (J i ^ m)
        (aeval (![1, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℂ) F.val)

def mixedConclusion (x : Fin 10 → Fin 3 → ℂ)
    (J : Fin 10 → Ideal (MvPolynomial (Fin 2) ℂ)) : Prop :=
  let I := fun i => homogeneousPointIdeal (x i)
  ∀ q : Fin 10 → ℕ, (∀ i, 0 < q i) →
    let R := Real.sqrt (∑ i, (q i : ℝ)^2)
    let δ := Real.sqrt (∑ i, ((q i : ℝ) / R - 1 / Real.sqrt 10)^2)
    (δ ≤ 0.000003 ∨ (δ ≤ 0.000425 ∧
      (500000 ≤ (∑ i, (q i : ℝ)) / 10 ∨ 1581139 ≤ R ∨ ∃ t : ℕ, R = (t : ℝ)))) →
    ∀ d : ℕ,
      Module.finrank ℂ ↥(homogeneousSubmodule (Fin 3) ℂ d ⊓
        Submodule.restrictScalars ℂ (⨅ i, I i ^ q i : Ideal (MvPolynomial (Fin 3) ℂ))) =
          (d+2).choose 2 - ∑ i, (q i + 1).choose 2 ∧
      ∃ e : ↥(homogeneousSubmodule (Fin 3) ℂ d) →ₗ[ℂ]
          (∀ i, MvPolynomial (Fin 2) ℂ ⧸ (J i ^ q i)),
        (∀ F i, e F i = Ideal.Quotient.mk (J i ^ q i)
          (aeval (![1, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℂ) F.val)) ∧
        (Function.Injective e ∨ Function.Surjective e)

def meanConclusion : Prop :=
  ∀ q : Fin 10 → ℕ, (∀ i, 0 < q i) →
    let R := Real.sqrt (∑ i, (q i : ℝ)^2)
    Real.sqrt (∑ i, ((q i : ℝ) / R - 1 / Real.sqrt 10)^2) ≤ 0.000425 →
    1581139 ≤ R → 500000 ≤ (∑ i, (q i : ℝ)) / 10

def strictConclusion (x : Fin 10 → Fin 3 → ℂ)
    (J : Fin 10 → Ideal (MvPolynomial (Fin 2) ℂ)) : Prop :=
  let I := fun i => homogeneousPointIdeal (x i)
  ∀ w : Fin 10 → ℝ, ∑ i, w i ^ 2 = 1 →
    Real.sqrt (∑ i, (w i - 1 / Real.sqrt 10)^2) ≤ 0.000425 →
    (∀ i, 0 < w i) ∧
    (∀ (d : ℕ) (q : Fin 10 → ℕ) (F : MvPolynomial (Fin 3) ℂ),
      0 < d → F ≠ 0 → F.IsHomogeneous d → (∀ i, F ∈ I i ^ q i) →
      (∑ i, w i * (q i : ℝ)) < (d : ℝ)) ∧
    (∀ (f : MvPolynomial (Fin 2) ℂ) (q : Fin 10 → ℕ),
      f ≠ 0 → 0 < f.totalDegree → (∀ i, f ∈ J i ^ q i) →
      (∑ i, w i * (q i : ℝ)) < (f.totalDegree : ℝ))

variable {x : Fin 10 → Fin 3 → ℂ}

theorem equal_for (hx : ∀ i, x i 0 ≠ 0) (g : EPI.Ten.VeryGeneral (chart ∘ x)) :
    equalConclusion x := by
  intro d m
  exact (system_rank hx (fun _ => m) d).trans
    (original_ten_equal_planeExact_binomial _ d m (plane_094 g (.inl ⟨m,rfl⟩) d))

theorem square_for (g : EPI.Ten.VeryGeneral (chart ∘ x)) :
    squareConclusion (fun i => vanishingIdeal ℂ {fun j : Fin 2 => x i j.succ / x i 0}) := by
  rw [chart_ideal]
  unfold squareConclusion
  intro d m h
  obtain ⟨e,he⟩ := original_ten_equal_evaluation_iso_of_exact_chi_zero (chart ∘ x) d m
    (plane_094 g (.inl ⟨m,rfl⟩) d) h
  apply square_map (q := fun _ : Fin 10 => m) (p := chart ∘ x) (d := d)
  rw [← he]
  exact e.bijective

theorem mixed_for (hx : ∀ i, x i 0 ≠ 0) (g : EPI.Ten.VeryGeneral (chart ∘ x)) :
    mixedConclusion x (fun i => vanishingIdeal ℂ {fun j : Fin 2 => x i j.succ / x i 0}) := by
  rw [chart_ideal]
  unfold mixedConclusion
  intro I q hp R δ h d
  have he := plane_094 (q := q) g (.inr ⟨hp,h⟩) d
  constructor
  · apply (system_rank hx q d).trans
    unfold planeExact jetLength at he
    simp only [original_plane_tri_eq_binomial] at he
    exact he
  apply maximal_map (q := q) (p := chart ∘ x) (d := d)
  rcases le_total (jetLength q) (tri (d+1)) with hl | hl
  · exact .inr (space_onto q _ _ hl he)
  · exact .inl ((space_empty _ _ _).mp (he.trans (Nat.sub_eq_zero_of_le hl)))

theorem mean_for : meanConclusion := by
  intro q hp R h hl
  exact norm_implies_mean094 hp h hl

theorem strict_for (hx : ∀ i, x i 0 ≠ 0) (g : EPI.Ten.VeryGeneral (chart ∘ x)) :
    strictConclusion x (fun i => vanishingIdeal ℂ {fun j : Fin 2 => x i j.succ / x i 0}) := by
  rw [chart_ideal]
  unfold strictConclusion
  intro I w hw h
  have hc : RealCap .large w := RealCap.of_distance hw
    ((Real.sqrt_le_iff.mp h).2.trans (by norm_num [Row.rho]))
  have s := AlgebraicGerm.EqualRay.mixed_strip_093 .large
  refine ⟨hc.coord, ?_, ?_⟩
  · intro d q F hd hn hF hq
    apply s.strict_orders g hc hd
    apply EPI.PlaneProduct.pos_iff.mpr
    refine ⟨affine F, (mem_system _ _ _ _).mpr ⟨affine_degree hF, ?_⟩, ?_⟩
    · exact fun i => (chart_order hF (hx i) _).mpr (hq i)
    · exact fun e => hn (affine_unique hF (isHomogeneous_zero ..) (e.trans (map_zero _).symm))
  · intro f q hn hd hq
    apply s.strict_orders g hc hd
    exact EPI.PlaneProduct.pos_iff.mpr ⟨f, (mem_system _ _ _ _).mpr ⟨le_rfl,hq⟩, hn⟩

end
end EPI.I_II.Explicit
