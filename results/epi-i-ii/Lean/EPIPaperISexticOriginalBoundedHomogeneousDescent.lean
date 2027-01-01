import EPIPaperISexticOriginalFormASaturation
import EPIPaperISexticOriginalANormalizationLayerCokernel
import EPIPaperISexticOriginalAMarkedPairFibreValues
import EPIPaperISexticOriginalBelowDegreeSix

/-! Paper I §13.3, k=0. The exact original binary homogeneous section
G of degree 6n, divided by the actual first coordinate A^n, satisfies
the literal ten ordered normalization branch equalities. The actual
affine descent supplies an original chart numerator. Clearing the
actual A denominators and the proved endpoint saturation yields a
plane form of the original degree n, not merely a larger numerator.
The original degree <6 injectivity gives uniqueness. -/
noncomputable section
open HomogeneousLocalization
namespace EPIPaperISexticProj
open E0AlgebraicSpecialization
open scoped OriginalANormalizationActions
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private theorem originalFormA_nonzero : formA K ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero (R := K) (0 : Fin 2)))
    (pow_ne_zero _ (MvPolynomial.X_ne_zero (R := K) (1 : Fin 2)))

private theorem ordinaryA_injective :
    Function.Injective (algebraMap (Poly K) (OrdA K)) := by
  intro x y he
  apply sub_eq_zero.mp
  have hz : algebraMap (Poly K) (OrdA K) (x-y) = 0 := by
    rw [map_sub,he,sub_self]
  obtain ⟨m,hm⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (formA K)) (OrdA K) (x-y)).mp hz
  obtain ⟨d,hd⟩ := m.property
  have hn : (m : Poly K) ≠ 0 := hd ▸ pow_ne_zero d (originalFormA_nonzero K)
  exact (mul_eq_zero.mp hm).resolve_left hn

theorem originalAVeroneseFraction_clear_numerator
    (n : ℕ) (G : OriginalAVeroneseNumerator K n) :
    algebraMap (SrcA K) (OrdA K) (originalAVeroneseFraction K n G) *
      (algebraMap (Poly K) (OrdA K) (formA K))^n =
      algebraMap (Poly K) (OrdA K) G.val := by
  have hn : 6*n = n • (6 : ℕ) := by rw [Nat.nsmul_eq_mul,Nat.mul_comm]
  let hG : G.val ∈ grade K (n • (6 : ℕ)) := hn ▸ G.property
  change (Away.mk (grade K) (formA_grade K) n G.val hG).val *
    (algebraMap (Poly K) (OrdA K) (formA K))^n = _
  rw [Away.val_mk,Localization.mk_eq_mk'_apply]
  let d : Submonoid.powers (formA K) := ⟨formA K ^ n,n,rfl⟩
  have hd := IsLocalization.mk'_spec (OrdA K) G.val d
  simpa only [d,map_pow] using hd

/-- Actual equality of normalized fractions produces an original plane
numerator in a possibly promoted degree, with exactly the same A powers. -/
theorem originalAVeronese_promoted_plane_preimage
    (n : ℕ) (G : OriginalAVeroneseNumerator K n)
    (hImage : ∃ a : AffineImageRing K, actualImageFactorRing K a =
      originalAVeroneseFraction K n G) :
    ∃ (k : ℕ) (p : ↥(planeGrade K (n+k))),
      literalSexticSubstitution K p.val = formA K ^ k * G.val := by
  obtain ⟨a,ha⟩ := hImage
  obtain ⟨g,hg⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨k,p,hp,hx⟩ := Away.mk_surjective (planeGrade K) (planeY_grade K 0) (planeWrite K g)
  let x := Away.mk (planeGrade K) (planeY_grade K 0) k p hp
  have hz : chartPullback K x = originalAVeroneseFraction K n G :=
    (congrArg (chartPullback K) hx).trans
      ((RingHom.congr_fun (actualImageFactorRing_comp K) g).symm.trans
        ((congrArg (actualImageFactorRing K) hg).trans ha))
  let S := OrdA K
  let j : Poly K →+* S := algebraMap (Poly K) S
  let v : SrcA K →+* S := algebraMap (SrcA K) S
  let A : S := j (formA K)
  have hpClear : v (chartPullback K x) * A^k = j (literalSexticSubstitution K p) :=
    chartPullback_Y0_clear_numerator K k p hp
  have hGClear : v (originalAVeroneseFraction K n G) * A^n = j G.val :=
    originalAVeroneseFraction_clear_numerator K n G
  have hCross : formA K ^ n * literalSexticSubstitution K p = formA K ^ k * G.val := by
    apply ordinaryA_injective K
    change j (formA K ^ n * literalSexticSubstitution K p) =
      j (formA K ^ k * G.val)
    simp only [map_mul,map_pow]
    change A^n * j (literalSexticSubstitution K p) = A^k * j G.val
    rw [← hpClear,← hGClear,hz]
    ac_rfl
  have hp' : MvPolynomial.IsHomogeneous p k := by
    change p ∈ planeGrade K k
    simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using hp
  let P : SexticPlanePoly K := (planeY K 0)^n * p
  have hP : P ∈ planeGrade K (n+k) := by
    change MvPolynomial.IsHomogeneous ((planeY K 0)^n * p) (n+k)
    have hh := ((show MvPolynomial.IsHomogeneous (planeY K 0) 1 from planeY_grade K 0).pow n).mul hp'
    simpa only [one_mul] using hh
  refine ⟨k,⟨P,hP⟩,?_⟩
  change literalSexticSubstitution K P = _
  have hsub : literalSexticSubstitution K P =
      formA K ^ n * literalSexticSubstitution K p := by
    simp only [P,map_mul,map_pow,literalSexticSubstitution_Y,forms_0]
  exact hsub.trans hCross

theorem literalSextic_original_formA_power_cancel_homogeneous [CharZero K]
    (n k : ℕ) (G : OriginalAVeroneseNumerator K n) :
    ∀ (p : ↥(planeGrade K (n+k))),
      literalSexticSubstitution K p.val = formA K ^ k * G.val →
      ∃ p₀ : ↥(planeGrade K n), literalSexticSubstitutionOnGrade K n p₀ = G := by
  induction k with
  | zero =>
    intro p hp
    have hd : p.val ∈ planeGrade K n := by
      simpa only [Nat.add_zero] using p.property
    refine ⟨⟨p.val,hd⟩,Subtype.ext ?_⟩
    change literalSexticSubstitution K p.val = G.val
    simpa only [pow_zero,one_mul] using hp
  | succ k ih =>
    intro p hp
    have hA : MvPolynomial.IsHomogeneous (formA K) 6 := formA_grade K
    have hG : MvPolynomial.IsHomogeneous G.val (6*n) := G.property
    have hH : formA K ^ k * G.val ∈ grade K (6*(n+k)) := by
      have hh := (hA.pow k).mul hG
      rw [show 6*k+6*n = 6*(n+k) by omega] at hh
      exact hh
    let H : OriginalAVeroneseNumerator K (n+k) := ⟨formA K ^ k * G.val,hH⟩
    have hstep : literalSexticSubstitution K p.val = formA K * H.val := by
      change literalSexticSubstitution K p.val = formA K * (formA K ^ k * G.val)
      exact hp.trans (by rw [pow_succ',mul_assoc])
    obtain ⟨q,hq⟩ := literalSextic_original_formA_cancel_homogeneous K (n+k) H p hstep
    exact ih q (congrArg Subtype.val hq)

variable [CharZero K] [IsAlgClosed K]

/-- Actual original ordered pair equalities of the normalized
homogeneous section suffice in the original degree, including the
small degrees where the ten conditions are not independent. -/
theorem originalSextic_homogeneous_descent_of_equal_pairs
    (n : ℕ) (G : OriginalAVeroneseNumerator K n)
    (h : ∀ i : ActualE0PairIndex,
      originalOrderedABranchRead K (false,i) (originalAVeroneseFraction K n G) =
      originalOrderedABranchRead K (true,i) (originalAVeroneseFraction K n G)) :
    ∃ p : ↥(planeGrade K n), literalSexticSubstitutionOnGrade K n p = G := by
  obtain ⟨k,p,hp⟩ := originalAVeronese_promoted_plane_preimage K n G
    (originalA_exists_image_of_equal_pairs K (originalAVeroneseFraction K n G) h)
  exact literalSextic_original_formA_power_cancel_homogeneous K n k G p hp

theorem originalSextic_bounded_homogeneous_descent_unique
    (n : ℕ) (hn : n < 6) (G : OriginalAVeroneseNumerator K n)
    (h : ∀ i : ActualE0PairIndex,
      originalOrderedABranchRead K (false,i) (originalAVeroneseFraction K n G) =
      originalOrderedABranchRead K (true,i) (originalAVeroneseFraction K n G)) :
    ∃! p : ↥(planeGrade K n), literalSexticSubstitutionOnGrade K n p = G := by
  obtain ⟨p,hp⟩ := originalSextic_homogeneous_descent_of_equal_pairs K n G h
  exact ⟨p,hp,fun q hq => originalSexticSubstitutionOnGrade_injective_lt_six K n hn
    (hq.trans hp.symm)⟩

end EPIPaperISexticProj
