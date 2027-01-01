import EPILemmaSevenTwoDualPlaneChart
import EPILemmaSevenTwoFixedRayTest
import EPIPaperIOriginalX0MarkedPointNativeReadback

/-! Lemma 7.2 on the actual dual projective plane of the actual binary
quadratic space. The principal affine open is transported by the
native D₊(X₀) open immersion. Every ground-field point of the very
same open reads back its unique normalized annihilator and is realized
by a general quartet in the original ordered ray directions. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module EPI.Leading EPI.Matching EPI.Quartet.Conic
namespace EPI.Quartet.SplitPencil.NativeLeadingPencilOpen
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open EPIPaperI.OriginalX0MarkedPointNativeReadback
open FixedRayOpen
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalX₀CoverParameterization_openImmersion

/-- Coordinates [1:B:A] are those of the annihilator in the ordered
basis (Y²,XY,X²) of the actual S₂. -/
def testPolynomial (r : Fin 3 → K × K) : Poly₂ K :=
  test (fun i => (C (r i).1,C (r i).2)) (X 1) (X 0)

theorem testPolynomial_eval (r : Fin 3 → K × K) (A B : K) :
    pointEval B A (testPolynomial r) = test r A B := by
  have h0 : pointEval B A (X 0) = B := by simp [pointEval]
  have h1 : pointEval B A (X 1) = A := by simp [pointEval]
  have hc (c : K) : pointEval B A (C c) = c := by simp [pointEval]
  simp only [testPolynomial,test,pairValue,map_mul,map_sub,map_pow,map_add,h0,h1,hc]

/-- An actual scheme open, not merely a set of parameter choices. -/
def goodOpen (r : Fin 3 → K × K) : (originalPlane K).Opens :=
  (parameterization K) ''ᵁ (PrimeSpectrum.basicOpen (testPolynomial r))

theorem goodOpen_le_chart (r : Fin 3 → K × K) :
    goodOpen r ≤ originalOpen K :=
  ((parameterization K).image_le_opensRange _).trans_eq
    (originalX₀CoverParameterization_range (K := K))

theorem point_mem_goodOpen (r : Fin 3 → K × K) (A B : K) :
    originalPointX₀ B A (IsLocalRing.closedPoint K) ∈ goodOpen r ↔
      test r A B ≠ 0 := by
  let x : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  change (originalPointX₀ B A) x ∈ goodOpen r ↔ _
  rw [originalPointX₀, Scheme.Hom.comp_apply]
  change (affineSpecAt B A) x ∈ (parameterization K) ⁻¹ᵁ goodOpen r ↔ _
  let U : (affinePlane K).Opens := PrimeSpectrum.basicOpen (testPolynomial r)
  have hU : (parameterization K) ⁻¹ᵁ ((parameterization K) ''ᵁ U) = U :=
    (parameterization K).preimage_image_eq U
  change (affineSpecAt B A) x ∈ (parameterization K) ⁻¹ᵁ ((parameterization K) ''ᵁ U) ↔ _
  rw [hU]
  let y : PrimeSpectrum (Poly₂ K) := (affineSpecAt B A) x
  change y ∈ PrimeSpectrum.basicOpen (testPolynomial r) ↔ _
  rw [PrimeSpectrum.mem_basicOpen]
  change testPolynomial r ∉ Ideal.comap (pointEval B A).toRingHom
    (IsLocalRing.maximalIdeal K) ↔ _
  rw [Ideal.mem_comap, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  change (pointEval B A) (testPolynomial r) ≠ 0 ↔ test r A B ≠ 0
  rw [testPolynomial_eval]

/-- Recover the coordinates of every actual coefficient-field point
in the native open, using the existing actual structural arrow. -/
theorem all_points_read_test (r : Fin 3 → K × K)
    (m : Spec (CommRingCat.of K) ⟶ originalPlane K)
    (hK : m ≫ Proj.toSpecCoeff (grade K) = 𝟙 (Spec (CommRingCat.of K)))
    (hm : ⊤ ≤ m ⁻¹ᵁ goodOpen r) :
    ∃ A B : K, m = originalPointX₀ B A ∧ test r A B ≠ 0 := by
  have hc : ⊤ ≤ m ⁻¹ᵁ originalOpen K :=
    hm.trans (m.preimage_mono (goodOpen_le_chart r))
  let phi := originalMarkCoefficient m hc hK
  let A := phi (X 1)
  let B := phi (X 0)
  have heval : phi = pointEval B A := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [pointEval,A,B]
  have hf : originalPointX₀ B A = m := by
    unfold originalPointX₀ affineSpecAt
    rw [← heval]
    exact originalMarkCoefficient_factor m hc hK
  let x : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  have hx : m x ∈ goodOpen r := hm (show x ∈ (⊤ : (Spec (CommRingCat.of K)).Opens) from trivial)
  rw [← hf] at hx
  exact ⟨A,B,hf.symm,(point_mem_goodOpen r A B).mp hx⟩

section NonemptyOpen
variable [CharZero K]

theorem goodOpen_nonempty (r : Fin 3 → K × K) (hr : ∀ i, r i ≠ 0) :
    goodOpen r ≠ ⊥ := by
  obtain ⟨A,B,h⟩ := test_nonempty r hr
  have hx := (point_mem_goodOpen r A B).mpr h
  intro hz
  rw [hz] at hx
  exact hx
end NonemptyOpen

private theorem axis_at (p t : K) :
    eval (markCoordinate (t,1)) (axis p) = t-p := by
  simp [axis, markCoordinate]
  change p * (1 : K) = p
  exact mul_one p

/-- Two distinct roots give linearly independent actual square forms. -/
theorem independent_squares (p q : K) (hpq : p ≠ q) :
    LinearIndependent K (![axis p ^ 2, axis q ^ 2] : Fin 2 → R K) := by
  rw [linearIndependent_fin2]
  constructor
  · change axis q ^ 2 ≠ 0
    intro h
    have e := congrArg (eval (markCoordinate (p,1))) h
    rw [map_pow,axis_at,map_zero] at e
    exact pow_ne_zero 2 (sub_ne_zero.mpr hpq) e
  · intro c h
    change c • axis q ^ 2 = axis p ^ 2 at h
    rw [smul_eq_C_mul] at h
    have e := congrArg (eval (markCoordinate (q,1))) h
    simp only [map_mul,eval_C,map_pow,axis_at,sub_self,
      zero_pow (by decide : 2 ≠ 0),mul_zero] at e
    exact pow_ne_zero 2 (sub_ne_zero.mpr hpq.symm) e.symm

variable [CharZero K]

/-- Equality, not only inclusion of the two square forms: the actual
leading symbol W equals its actual normalized annihilator kernel. -/
theorem exact_leading_pencil {a b c d : K × K} (hG : General a b c d)
    (A B p q : K) (hpq : p ≠ q) (hA : p*q = A) (hB : (p+q)/2 = B)
    (hp : axis p^2 ∈ W a b c d) (hq : axis q^2 ∈ W a b c d) :
    W a b c d = DualPlaneChart.pencil A B := by
  let := forms_finite K 2
  let : Module.Finite K (DualPlaneChart.pencil A B) := by
    unfold DualPlaneChart.pencil
    infer_instance
  let : Module.Finite K (W a b c d) := by
    unfold W
    infer_instance
  let f : Fin 2 → R K := ![axis p^2,axis q^2]
  let S := Submodule.span K (Set.range f)
  have hS : Module.finrank K S = 2 := by
    change Module.finrank K (Submodule.span K (Set.range f)) = 2
    have hli : LinearIndependent K f := independent_squares p q hpq
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hpRoot : A - 2*B*p+p^2 = 0 := by
    rw [← hA,← hB]
    field_simp
    ring
  have hqRoot : A - 2*B*q+q^2 = 0 := by
    rw [← hA,← hB]
    field_simp
    ring
  have hw : S ≤ W a b c d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hp
    · exact hq
  have hP : S ≤ DualPlaneChart.pencil A B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact DualPlaneChart.square_mem_pencil A B p hpRoot
    · exact DualPlaneChart.square_mem_pencil A B q hqRoot
  exact (Submodule.eq_of_le_of_finrank_eq hw (hS.trans (W_rank hG).symm)).symm.trans
    (Submodule.eq_of_le_of_finrank_eq hP (hS.trans (DualPlaneChart.pencil_rank A B).symm))

variable [IsAlgClosed K]

/-- Paper I, Lemma 7.2: a nonempty actual open in the dual plane chart of Gr(2,S₂), every point
realized with the fixed ordered edge directions. The proof works for either diagram, hence for
every even quartet, without moving its marked directions. -/
theorem actual_lemma_seven_two (v : Diagram) (r : Fin 3 → K × K)
    (hDistinct : ∀ i j : Fin 3, i ≠ j → area 0 (r i) (r j) ≠ 0) :
    ∃ O : (originalPlane K).Opens, O = goodOpen r ∧ O ≤ originalOpen K ∧ O ≠ ⊥ ∧
      ∀ (m : Spec (CommRingCat.of K) ⟶ originalPlane K),
        m ≫ Proj.toSpecCoeff (grade K) = 𝟙 (Spec (CommRingCat.of K)) →
        ⊤ ≤ m ⁻¹ᵁ O →
        ∃ A B : K, m = originalPointX₀ B A ∧
          ∃ p : K, ∃ a b c d : K × K, General a b c d ∧
            Directions v p (slope p 0 (r 0)) (slope p 0 (r 1)) (slope p 0 (r 2)) a b c d ∧
            (∀ i : Fin 3, Along p (slope p 0 (r i)) 0 (r i)) ∧
            W a b c d = DualPlaneChart.pencil A B := by
  have hn : ∀ i, r i ≠ 0 := by
    intro i hi
    fin_cases i
    · change r (0 : Fin 3) = 0 at hi
      exact hDistinct 0 1 (by decide) (by rw [hi]; simp)
    · change r (1 : Fin 3) = 0 at hi
      exact hDistinct 1 2 (by decide) (by rw [hi]; simp)
    · change r (2 : Fin 3) = 0 at hi
      exact hDistinct 2 0 (by decide) (by rw [hi]; simp)
  refine ⟨goodOpen r,rfl,goodOpen_le_chart r,goodOpen_nonempty r hn,?_⟩
  intro m hm hO
  obtain ⟨A,B,hAB,hTest⟩ := all_points_read_test r m hm hO
  obtain ⟨p,q,hpq,hA,hB,a,b,c,d,hG,hDir,hAlong,hp,hq⟩ :=
    realization_of_test v r hDistinct A B hTest
  exact ⟨A,B,hAB,p,a,b,c,d,hG,hDir,hAlong,exact_leading_pencil hG A B p q hpq hA hB hp hq⟩

end
end EPI.Quartet.SplitPencil.NativeLeadingPencilOpen
