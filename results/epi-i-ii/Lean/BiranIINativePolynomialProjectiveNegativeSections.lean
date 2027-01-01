import EPIPaperICriticalProjectiveGlobalSectionOverlap
import EPIPaperICriticalProjectiveCoordinatePowerDivisibility

/-! The signed-degree extension of the already checked polynomial
coordinate fraction argument. It applies directly to the original
Option(Fin 2) homogeneous labels, so degree -1 never requires an
artificial Nat truncation or a separate SymmetricAlgebra model. -/
namespace BiranII.NativePolynomialProjectiveNegativeSections
open AlgebraicGeometry CategoryTheory MvPolynomial
open EPIPaperI.CriticalProjectiveCoordinatePowerDivisibility
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u v

variable {σ : Type v} (R : Type u) [CommRing R]

local notation "G" => (MvPolynomial.homogeneousSubmodule σ R)
local notation "U" i:arg => (Proj.basicOpen G (MvPolynomial.X i))

private theorem coord_degree (i : σ) : (MvPolynomial.X i : MvPolynomial σ R) ∈ G 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R i)

private theorem coord_pow_degree (i : σ) (a : ℕ) :
    (MvPolynomial.X i : MvPolynomial σ R) ^ a ∈ G (a * 1) := by
  simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded a (coord_degree R i)

private theorem coord_open_le_power (i : σ) (a : ℕ) :
    U i ≤ Proj.basicOpen G ((MvPolynomial.X i) ^ a) :=
  fun x hx hp ↦ hx (x.isPrime.mem_of_pow_mem a hp)

private def res {d : ℤ} (s : Γ(Proj.twistingSheaf G d,⊤)) (i : σ) :
    Γ(Proj.twistingSheaf G d,U i) :=
  (Proj.twistingSheaf G d).presheaf.map (homOfLE le_top).op s

private def frac {d : ℤ} (i : σ) {a n : ℕ} (h : (n : ℤ) = (a * 1 : ℕ) + d)
    (F : G n) : Γ(Proj.twistingSheaf G d,U i) :=
  Proj.twistingSheaf.const h F.val (X i ^ a) F.property (coord_pow_degree R i a)
    (U i) (coord_open_le_power R i a)

private theorem exists_fraction {d : ℤ} (s : Γ(Proj.twistingSheaf G d,⊤)) (i : σ) :
    ∃ (a n : ℕ) (h : (n : ℤ) = (a * 1 : ℕ) + d) (F : G n),
      res R s i = frac R i h F := by
  obtain ⟨a,n,h,f,hf,he⟩ :=
    Proj.twistingSheaf.exists_eq_const_basicOpen
      (coord_degree R i) Nat.zero_lt_one (res R s i)
  exact ⟨a,n,h,⟨f,hf⟩,he⟩

private theorem cross {d : ℤ} (s : Γ(Proj.twistingSheaf G d,⊤))
    (i j : σ) {a b n m : ℕ}
    (hi : (n : ℤ) = (a * 1 : ℕ) + d) (hj : (m : ℤ) = (b * 1 : ℕ) + d)
    (F : G n) (P : G m)
    (hF : res R s i = frac R i hi F) (hP : res R s j = frac R j hj P) :
    X j ^ b * F.val = X i ^ a * P.val := by
  let W := Proj.basicOpen G ((X i : MvPolynomial σ R) * X j)
  have hw : W ≤ U i ⊓ U j := (Proj.basicOpen_mul G (X i) (X j)).le
  have hI := HomogeneousIdeal.mem_irrelevant_of_mem G two_pos
    (SetLike.mul_mem_graded (coord_degree R i) (coord_degree R j))
  have e : (Proj.twistingSheaf G d).presheaf.map (homOfLE (hw.trans inf_le_left)).op (res R s i) =
    (Proj.twistingSheaf G d).presheaf.map (homOfLE (hw.trans inf_le_right)).op (res R s j) :=
    Proj.twistingSheaf.ext fun _ ↦ rfl
  rw [hF,hP,frac,frac,Proj.twistingSheaf.res_const,Proj.twistingSheaf.res_const,
    Proj.twistingSheaf.const_eq_const_iff hI] at e
  obtain ⟨q,hq⟩ := e
  exact sub_eq_zero.mp ((((MvPolynomial.isRegular_X (n := i) (R := R)).mul
    (MvPolynomial.isRegular_X (n := j) (R := R))).pow q).left.mul_left_eq_zero_iff.mp hq)

theorem actual_native_polynomial_projective_negative_sections [Nontrivial σ]
    (d : ℤ) (hd : d < 0) (s : Γ(Proj.twistingSheaf G d,⊤)) : s = 0 := by
  classical
  choose a n h F e using fun i : σ => exists_fraction R s i
  have hrel (i j : σ) : X j ^ a j * (F i).val = X i ^ a i * (F j).val :=
    cross R s i j (h i) (h j) (F i) (F j) (e i) (e j)
  obtain ⟨i₀,i₁,hi⟩ := exists_pair_ne σ
  obtain ⟨Q,hQ⟩ := coordinate_power_dvd_other_pow_mul hi
    (a i₀) (a i₁) (F i₀).val ⟨(F i₁).val,hrel i₀ i₁⟩
  have hFQ (i : σ) : (F i).val = (X i : MvPolynomial σ R) ^ a i * Q := by
    apply ((MvPolynomial.isRegular_X (n := i₀) (R := R)).pow (a i₀)).left
    beta_reduce
    rw [← hrel i₀ i,hQ]
    ac_rfl
  have hpower : (X i₀ : MvPolynomial σ R) ^ a i₀ ∈ G (a i₀) := by
    simpa only [Nat.mul_one] using coord_pow_degree R i₀ (a i₀)
  have hG : (X i₀ : MvPolynomial σ R) ^ a i₀ * Q ∈ G (n i₀) :=
    hQ ▸ (F i₀).property
  have hnot : ¬ a i₀ ≤ n i₀ := by
    have h₀ := h i₀
    simp only [Nat.mul_one] at h₀
    omega
  have hzero : (X i₀ : MvPolynomial σ R) ^ a i₀ * Q = 0 := by
    have hz := DirectSum.coe_decompose_mul_of_left_mem_of_not_le G (b := Q) hpower hnot
    rw [DirectSum.decompose_of_mem_same G hG] at hz
    exact hz
  have hQzero : Q = 0 := by
    apply ((MvPolynomial.isRegular_X (n := i₀) (R := R)).pow (a i₀)).left
    simpa only [mul_zero] using hzero
  have hFzero (i : σ) : F i = 0 := by
    apply Subtype.ext
    change (F i).val = 0
    rw [hFQ i,hQzero,mul_zero]
  have hres (i : σ) : res R s i = 0 := by
    rw [e i,hFzero i,frac]
    exact Proj.twistingSheaf.const_zero ..
  have hcov : (⨆ i : σ, U i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G (MvPolynomial.X : σ → MvPolynomial σ R)
      (MvPolynomial.irrelevant_eq_span_X σ R).le
  apply Proj.twistingSheaf.ext
  intro x
  have hx : x.val ∈ ⨆ i : σ, U i := hcov.symm ▸ x.property
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have hr := Proj.twistingSheaf.res_apply (homOfLE (le_top (a := U i))) s ⟨x.val,hi⟩
  change (res R s i).val ⟨x.val,hi⟩ = s.val x at hr
  have hv := congrArg (fun t : Γ(Proj.twistingSheaf G d,U i) => t.val ⟨x.val,hi⟩) (hres i)
  exact hr.symm.trans (hv.trans (by rfl))

end
end BiranII.NativePolynomialProjectiveNegativeSections
