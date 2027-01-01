import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.RingTheory.ReesAlgebra.AffineBlowup

/-! One ordered affine mark, using the actual degree-zero Rees chart rings.
This file contracts an *already given base element*, including exponent zero.
It does not identify all global blowup sections or change the mark. -/

namespace EPIOneMarkedRees
open MvPolynomial HomogeneousLocalization AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
noncomputable section

abbrev R (K : Type*) [Field K] := MvPolynomial (Fin 2) K

def markCoordinate {K : Type*} (p : K × K) : Fin 2 → K :=
  Fin.cases p.1 (fun _ : Fin 1 => p.2)

def markedGenerator {K : Type*} [Field K] (p : K × K) (i : Fin 2) : R K :=
  X i - C (markCoordinate p i)

def markedIdeal {K : Type*} [Field K] (p : K × K) : Ideal (R K) :=
  Ideal.span (Set.range (markedGenerator p))

theorem markedGenerator_mem {K : Type*} [Field K] (p : K × K) (i : Fin 2) :
    markedGenerator p i ∈ markedIdeal p :=
  Ideal.subset_span ⟨i, rfl⟩

private def degree2 (d : Fin 2 →₀ ℕ) : ℕ := d 0 + d 1

private theorem degree2_add (d e : Fin 2 →₀ ℕ) : degree2 (d + e) = degree2 d + degree2 e := by
  simp only [degree2, Finsupp.add_apply]
  omega

private theorem degree2_single (i : Fin 2) (n : ℕ) :
    degree2 (Finsupp.single i n) = n := by
  fin_cases i <;> simp [degree2]

private def originIdeal (K : Type*) [Field K] : Ideal (R K) :=
  Ideal.span (Set.range (X : Fin 2 → R K))

private def orderIdeal (K : Type*) [Field K] (m : ℕ) : Ideal (R K) where
  carrier := { f : R K | ∀ d : Fin 2 →₀ ℕ, degree2 d < m → f.coeff d = 0 }
  zero_mem' := by
    intro d _
    simp
  add_mem' := by
    intro f g hf hg d hd
    change (f + g).coeff d = 0
    rw [show (f + g).coeff d = f.coeff d + g.coeff d from by simp,
      hf d hd, hg d hd, add_zero]
  smul_mem' := by
    intro f g hg d hd
    change (f * g).coeff d = 0
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hsum : ij.1 + ij.2 = d := Finset.mem_antidiagonal.mp hij
    have hdeg := (degree2_add ij.1 ij.2).symm.trans (congrArg degree2 hsum)
    rw [hg ij.2 (by omega), mul_zero]

private theorem mul_order_le {K : Type*} [Field K] (m n : ℕ) :
    orderIdeal K m * orderIdeal K n ≤ orderIdeal K (m + n) := by
  refine Ideal.mul_le.mpr fun f hf g hg => ?_
  intro d hd
  change (f * g).coeff d = 0
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have hsum : ij.1 + ij.2 = d := Finset.mem_antidiagonal.mp hij
  have hdeg := (degree2_add ij.1 ij.2).symm.trans (congrArg degree2 hsum)
  by_cases hmid : degree2 ij.1 < m
  · rw [hf ij.1 hmid, zero_mul]
  · rw [hg ij.2 (by omega), mul_zero]

private theorem origin_le_order_one {K : Type*} [Field K] :
    originIdeal K ≤ orderIdeal K 1 := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩ d hd
  have hx : (X i : R K) = monomial (Finsupp.single i 1) 1 := by
    simpa only [pow_one] using (X_pow_eq_monomial (R := K) (n := i) (e := 1))
  change (X i : R K).coeff d = 0
  rw [hx, coeff_monomial]
  refine ite_eq_right fun he => ?_
  have he1 := degree2_single i 1
  rw [he] at he1
  omega

private theorem origin_pow_le_order {K : Type*} [Field K] (m : ℕ) :
    originIdeal K ^ m ≤ orderIdeal K m := by
  induction m with
  | zero => exact fun f _ d h => False.elim (Nat.not_lt_zero _ h)
  | succ m ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih origin_le_order_one).trans (mul_order_le m 1)

private theorem index_eq (d : Fin 2 →₀ ℕ) :
    Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) = d := by
  ext i
  fin_cases i <;> simp [Finsupp.add_apply]

private theorem monomial_mem_origin_pow {K : Type*} [Field K]
    (d : Fin 2 →₀ ℕ) (c : K) {m : ℕ} (h : m ≤ degree2 d) :
    (monomial d c : R K) ∈ originIdeal K ^ m := by
  apply Ideal.pow_le_pow_right h
  have hx : (X 0 : R K) ∈ originIdeal K := Ideal.subset_span ⟨0, rfl⟩
  have hy : (X 1 : R K) ∈ originIdeal K := Ideal.subset_span ⟨1, rfl⟩
  have hp : (X 0 : R K)^d 0 * (X 1 : R K)^d 1 ∈ originIdeal K ^ degree2 d := by
    rw [degree2, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx _) (Ideal.pow_mem_pow hy _)
  have hCp := Ideal.mul_mem_left (originIdeal K ^ degree2 d) (C c) hp
  rw [← mul_assoc, C_mul_X_pow_eq_monomial, ← monomial_add_single, index_eq] at hCp
  exact hCp

private theorem origin_pow_iff_order {K : Type*} [Field K] (m : ℕ) (f : R K) :
    f ∈ originIdeal K ^ m ↔ f ∈ orderIdeal K m := by
  refine ⟨fun h => origin_pow_le_order (K := K) m h, fun hf => ?_⟩
  have hsum : (∑ d ∈ f.support, monomial d (f.coeff d)) ∈ originIdeal K ^ m := by
    refine Submodule.sum_mem _ fun d hd => monomial_mem_origin_pow d _ ?_
    exact Nat.le_of_not_gt fun h => (mem_support_iff.mp hd) (hf d h)
  rwa [support_sum_monomial_coeff] at hsum

private theorem origin_cancel_pow {K : Type*} [Field K] (i : Fin 2)
    (m r : ℕ) (f : R K) (h : (X i : R K)^r * f ∈ originIdeal K ^ (r + m)) :
    f ∈ originIdeal K ^ m := by
  apply (origin_pow_iff_order m f).mpr
  intro d hd
  have hdegree : degree2 (Finsupp.single i r + d) < r + m := by
    rw [degree2_add, degree2_single]
    omega
  have hh : (X i : R K)^r * f ∈ orderIdeal K (r + m) :=
    origin_pow_le_order (K := K) (r + m) h
  have hz : ((X i : R K)^r * f).coeff (Finsupp.single i r + d) = 0 :=
    hh _ hdegree
  rwa [X_pow_eq_monomial, coeff_monomial_mul, one_mul] at hz

private def centerShift {K : Type*} [Field K] (p : K × K) : R K ≃ₐ[K] R K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (markedGenerator p))
    (MvPolynomial.aeval (fun i : Fin 2 => (X i : R K) + C (markCoordinate p i)))
    (MvPolynomial.algHom_ext fun i => by
      simp [markedGenerator, AlgHom.comp_apply, MvPolynomial.algebraMap_eq])
    (MvPolynomial.algHom_ext fun i => by
      simp [markedGenerator, AlgHom.comp_apply])

private theorem centerShift_X {K : Type*} [Field K] (p : K × K) (i : Fin 2) :
    centerShift p (X i) = markedGenerator p i :=
  MvPolynomial.aeval_X _ _

private theorem map_originIdeal {K : Type*} [Field K] (p : K × K) :
    (originIdeal K).map (centerShift p).toRingHom = markedIdeal p := by
  rw [originIdeal, markedIdeal, Ideal.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨g, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (centerShift_X p i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨X i, ⟨i, rfl⟩, centerShift_X p i⟩

private theorem centered_mem_pow {K : Type*} [Field K] (p : K × K) (m : ℕ) (f : R K) :
    centerShift p f ∈ markedIdeal p ^ m ↔ f ∈ originIdeal K ^ m := by
  rw [← map_originIdeal p, ← Ideal.map_pow]
  exact Ideal.apply_mem_of_equiv_iff (f := (centerShift p).toRingEquiv)

theorem centered_cancel_pow {K : Type*} [Field K] (p : K × K) (i : Fin 2)
    (m r : ℕ) (f : R K) (h : markedGenerator p i ^ r * f ∈ markedIdeal p ^ (r + m)) :
    f ∈ markedIdeal p ^ m := by
  obtain ⟨g, rfl⟩ := (centerShift p).surjective f
  rw [← centerShift_X p i, ← map_pow, ← map_mul] at h
  exact (centered_mem_pow p m g).mpr
    (origin_cancel_pow i m r g ((centered_mem_pow p (r + m) _).mp h))

private theorem markedGenerator_regular {K : Type*} [Field K] (p : K × K) (i : Fin 2) :
    IsLeftRegular (markedGenerator p i) := by
  have hne : markedGenerator p i ≠ 0 := by
    rw [← centerShift_X p i]
    intro h
    apply (MvPolynomial.X_ne_zero i : (X i : R K) ≠ 0)
    exact (centerShift p).injective (h.trans (map_zero (centerShift p)).symm)
  exact fun _ _ h => mul_left_cancel₀ hne h

abbrev actualGrading {K : Type*} [Field K] (p : K × K) := reesAlgebra.grade (markedIdeal p)

def degreeOne {K : Type*} [Field K] (p : K × K) (i : Fin 2) : reesAlgebra (markedIdeal p) :=
  reesAlgebra.monomialDegreeOne (markedGenerator_mem p i)

theorem degreeOne_mem {K : Type*} [Field K] (p : K × K) (i : Fin 2) :
    degreeOne p i ∈ actualGrading p 1 :=
  reesAlgebra.monomialDegreeOne_mem_grade (markedGenerator_mem p i)

abbrev NativeChart {K : Type*} [Field K] (p : K × K) (i : Fin 2) :=
  Away (actualGrading p) (degreeOne p i)

/-- The canonical coefficient map, with the exact graded-algebra instance made explicit. -/
abbrev nativeCoeff {K : Type*} [Field K] (p : K × K) (i : Fin 2) :
    R K →+* NativeChart p i :=
  @algebraMap (R K) (NativeChart p i) _ _
    (HomogeneousLocalization.algebra (actualGrading p) (Submonoid.powers (degreeOne p i)))

abbrev AffineChart {K : Type*} [Field K] (p : K × K) (i : Fin 2) :=
  (markedIdeal p).affineBlowup (markedGenerator p i) (Localization.Away (markedGenerator p i))

def chartEquiv {K : Type*} [Field K] (p : K × K) (i : Fin 2) :
    NativeChart p i ≃ₐ[R K] AffineChart p i :=
  reesAlgebra.awayEquivAffineBlowup (Localization.Away (markedGenerator p i))
    (markedGenerator_mem p i)

def chartInclusion {K : Type*} [Field K] (p : K × K) (i : Fin 2) :
    Spec (CommRingCat.of (NativeChart p i)) ⟶ Proj (actualGrading p) :=
  Proj.awayι (actualGrading p) (degreeOne p i) (degreeOne_mem p i) Nat.one_pos

theorem chartInclusion_comp_coeff {K : Type*} [Field K] (p : K × K) (i : Fin 2) :
    chartInclusion p i ≫ Proj.toSpecCoeff (actualGrading p) =
      Spec.map (CommRingCat.ofHom (algebraMap (R K) (NativeChart p i))) :=
  Proj.awayι_toSpecCoeff (actualGrading p) (degreeOne_mem p i) Nat.one_pos

theorem chartEquiv_ratio {K : Type*} [Field K] (p : K × K) (i j : Fin 2) :
    (chartEquiv p i
      (Away.mk (actualGrading p) (degreeOne_mem p i) 1 (degreeOne p j)
        (by simpa using degreeOne_mem p j)) : Localization.Away (markedGenerator p i)) =
    TauCeti.Localization.divBy (markedGenerator p j) (markedGenerator p i) :=
  congrArg Subtype.val
    (reesAlgebra.awayEquivAffineBlowup_apply_mk_monomialDegreeOne
      (Localization.Away (markedGenerator p i)) (markedGenerator_mem p i) (markedGenerator_mem p j))

private theorem affine_contraction {K : Type*} [Field K] (p : K × K) (i : Fin 2)
    (m : ℕ) (f : R K) :
    algebraMap (R K) (AffineChart p i) f ∈ (markedIdeal p ^ m).map
      (algebraMap (R K) (AffineChart p i)) ↔ f ∈ markedIdeal p ^ m := by
  refine ⟨fun hf => ?_, Ideal.mem_map_of_mem _⟩
  let a := markedGenerator p i
  let ι := algebraMap (R K) (AffineChart p i)
  have hι : Function.Injective ι :=
    Ideal.algebraMap_affineBlowup_injective (I := markedIdeal p) (S := Localization.Away a)
      (markedGenerator_regular p i)
  rw [Ideal.map_pow, Ideal.map_algebraMap_affineBlowup (markedGenerator_mem p i),
    Ideal.span_singleton_pow] at hf
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hf
  change c * ι a ^ m = ι f at hc
  obtain ⟨r, y, hy, hcy⟩ := Ideal.exists_pow_mul_eq_algebraMap_affineBlowup
    (markedGenerator_mem p i) c
  change ι a ^ r * c = ι y at hcy
  have he : a^r * f = a^m * y := hι (by
    calc
      ι (a^r * f) = ι a ^ r * (c * ι a ^ m) := by
        rw [map_mul, map_pow, hc]
      _ = ι a ^ m * (ι a ^ r * c) := by ac_rfl
      _ = ι (a^m * y) := by rw [hcy, map_mul, map_pow])
  apply centered_cancel_pow p i m r f
  change a ^ r * f ∈ markedIdeal p ^ (r + m)
  rw [he, add_comm r m, pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (markedGenerator_mem p i) _) hy

theorem nativeChart_contraction {K : Type*} [Field K] (p : K × K) (i : Fin 2)
    (m : ℕ) (f : R K) :
    nativeCoeff p i f ∈ (markedIdeal p ^ m).map
      (nativeCoeff p i) ↔ f ∈ markedIdeal p ^ m := by
  let : Algebra (R K) (NativeChart p i) :=
    HomogeneousLocalization.algebra (actualGrading p) (Submonoid.powers (degreeOne p i))
  let e : NativeChart p i ≃ₐ[R K] AffineChart p i := chartEquiv p i
  have hcoeff (x : R K) :
      e (nativeCoeff p i x) = algebraMap (R K) (AffineChart p i) x := by
    change e (algebraMap (R K) (NativeChart p i) x) = algebraMap (R K) (AffineChart p i) x
    exact AlgEquiv.commutes (R := R K) (A₁ := NativeChart p i) (A₂ := AffineChart p i) e x
  have he : (e.toRingHom).comp (nativeCoeff p i) =
      algebraMap (R K) (AffineChart p i) := RingHom.ext hcoeff
  have hmap :
      ((markedIdeal p ^ m).map (nativeCoeff p i)).map e.toRingHom =
        (markedIdeal p ^ m).map (algebraMap (R K) (AffineChart p i)) := by
    rw [Ideal.map_map, he]
  have hiff := Ideal.apply_mem_of_equiv_iff (f := e.toRingEquiv)
    (I := (markedIdeal p ^ m).map (nativeCoeff p i))
    (x := nativeCoeff p i f)
  change e (nativeCoeff p i f) ∈
      ((markedIdeal p ^ m).map (nativeCoeff p i)).map e.toRingHom ↔ _ at hiff
  rw [hmap, hcoeff f] at hiff
  exact hiff.symm.trans (affine_contraction p i m f)

theorem twoNativeCharts_contraction {K : Type*} [Field K] (p : K × K)
    (m : ℕ) (f : R K) :
    (∀ i : Fin 2, nativeCoeff p i f ∈ (markedIdeal p ^ m).map
      (nativeCoeff p i)) ↔ f ∈ markedIdeal p ^ m :=
  ⟨fun h => (nativeChart_contraction p 0 m f).mp (h 0),
    fun h i => (nativeChart_contraction p i m f).mpr h⟩

end
end EPIOneMarkedRees
