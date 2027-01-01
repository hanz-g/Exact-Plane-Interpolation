import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Exact independent-tag coefficient of an exterior minor. The coefficient
ring is arbitrary, so it can contain all regular Laurent factors after
clearing their explicit poles. This retains independent tags, unlike a
single-parameter rank specialization. -/
namespace EPI.Polar.IndependentSlots
open Matrix MvPolynomial Finset
set_option autoImplicit false
noncomputable section

variable {R I J T : Type*} [CommRing R]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def slotMatrix (A : Matrix I J R) (B : Matrix J I R) :
    Matrix I I (MvPolynomial J R) :=
  A.map (MvPolynomial.C (σ := J)) * diagonal (fun j => X j) *
    B.map (MvPolynomial.C (σ := J))

omit [Fintype I] [DecidableEq I] in
theorem slot_apply (A : Matrix I J R) (B : Matrix J I R) (i k : I) :
    slotMatrix A B i k = ∑ j, C (A i j) * X j * C (B j k) := by
  unfold slotMatrix
  rw [Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal]
  rfl

/-- Kill slots outside a chosen injection, keeping the actual corresponding
columns and rows. This holds for any size of the chosen set. -/
theorem restrict_slots [Fintype T] [DecidableEq T]
    (A : Matrix I J R) (B : Matrix J I R) (e : T → J)
    (he : Function.Injective e) :
    (killCompl (R := R) he).toRingHom.mapMatrix (slotMatrix A B) =
      slotMatrix (A.submatrix id e) (B.submatrix e id) := by
  classical
  apply Matrix.ext
  intro i k
  change killCompl he (slotMatrix A B i k) =
    slotMatrix (A.submatrix id e) (B.submatrix e id) i k
  rw [slot_apply, slot_apply, map_sum]
  simp only [map_mul, killCompl_C]
  let F : J → MvPolynomial T R :=
    fun j => C (A i j) * killCompl he (X j : MvPolynomial J R) * C (B j k)
  change ∑ j, F j = ∑ t, C (A i (e t)) * X t * C (B (e t) k)
  have hOff (j : J) (hj : j ∉ Set.range e) : F j = 0 := by
    have h : killCompl he (X j : MvPolynomial J R) = 0 := by
      rw [killCompl, aeval_X, dite_eq_right hj]
    simp [F, h]
  calc
    ∑ j, F j = ∑ j ∈ univ.image e, F j := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ hj
      apply hOff
      rintro ⟨t, rfl⟩
      exact hj (mem_image_of_mem e (mem_univ t))
    _ = ∑ t, F (e t) := sum_image he.injOn
    _ = ∑ t, C (A i (e t)) * X t * C (B (e t) k) := by
      apply sum_congr rfl
      intro t _
      have h : killCompl he (X (e t) : MvPolynomial J R) = X t := by
        rw [← rename_X e, killCompl_rename_app]
      simp only [F, h]

def allOnce (I : Type*) [Fintype I] [DecidableEq I] : I →₀ ℕ :=
  Finsupp.indicator univ (fun _ _ => 1)

/-- Exact squarefree coefficient for a selected family of as many distinct
slots as the exterior degree: the product of its two whole determinants. -/
theorem selected_slot_coefficient
    (A : Matrix I J R) (B : Matrix J I R) (e : I → J)
    (he : Function.Injective e) :
    (slotMatrix A B).det.coeff ((allOnce I).mapDomain e) =
      (A.submatrix id e).det * (B.submatrix e id).det := by
  classical
  let S : Matrix I I R := A.submatrix id e
  let T' : Matrix I I R := B.submatrix e id
  have hk := MvPolynomial.coeff_killCompl (R := R)
    (p := (slotMatrix A B).det) (s := allOnce I) he
  have hm : killCompl he ((slotMatrix A B).det) = (slotMatrix S T').det := by
    change (killCompl he).toRingHom ((slotMatrix A B).det) = _
    rw [RingHom.map_det, restrict_slots A B e he]
  rw [← hk, hm]
  unfold slotMatrix
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  let C₀ : R →+* MvPolynomial I R := C
  have hS : (S.map C₀).det = C₀ S.det := (C₀.map_det S).symm
  have hT : (T'.map C₀).det = C₀ T'.det := (C₀.map_det T').symm
  change ( (S.map C₀).det * (∏ i, (X i : MvPolynomial I R)) *
    (T'.map C₀).det).coeff (allOnce I) = S.det * T'.det
  rw [hS, hT]
  have hmul : C₀ S.det * (∏ i, (X i : MvPolynomial I R)) * C₀ T'.det =
      C (S.det * T'.det) * (∏ i, (X i : MvPolynomial I R)) := by
    change C S.det * _ * C T'.det = _
    rw [map_mul]
    ring
  rw [hmul, coeff_C_mul]
  have hc : (∏ i, (X i : MvPolynomial I R)).coeff (allOnce I) = 1 := by
    simpa [allOnce] using (coeff_prod_X_pow (R := R) (allOnce I) (fun _ => 1) univ)
  rw [hc, mul_one]

/-- Repeated slot choices cannot contribute in exterior degree card I.
Restrict to the support of the actual monomial: too few slots force the
rectangular determinant to vanish. -/
theorem small_support_coefficient_zero [IsDomain R]
    (A : Matrix I J R) (B : Matrix J I R) (s : J →₀ ℕ)
    (hs : s.support.card < Fintype.card I) : (slotMatrix A B).det.coeff s = 0 := by
  classical
  let e : (↥s.support) → J := Subtype.val
  have he : Function.Injective e := Subtype.val_injective
  let d := s.comapDomain e he.injOn
  have hd : d.mapDomain e = s := Finsupp.mapDomain_comapDomain e he s
    (fun j hj => ⟨⟨j, hj⟩, rfl⟩)
  let S := A.submatrix id e
  let T' := B.submatrix e id
  have hm : killCompl he ((slotMatrix A B).det) = (slotMatrix S T').det := by
    change (killCompl he).toRingHom ((slotMatrix A B).det) = _
    rw [RingHom.map_det, restrict_slots A B e he]
  have hdet : (slotMatrix S T').det = 0 := by
    by_contra hn
    have hRank := Matrix.rank_of_det_ne_zero hn
    have hA : (S.map (C (σ := ↥s.support))).rank ≤ Fintype.card (↥s.support) :=
      Matrix.rank_le_card_width _
    have hBound : (slotMatrix S T').rank ≤ Fintype.card (↥s.support) := by
      unfold slotMatrix
      exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans hA)
    have hCard : Fintype.card (↥s.support) = s.support.card := Fintype.card_coe _
    omega
  calc
    (slotMatrix A B).det.coeff s = (slotMatrix A B).det.coeff (d.mapDomain e) :=
      congrArg (slotMatrix A B).det.coeff hd.symm
    _ = (killCompl he ((slotMatrix A B).det)).coeff d := (coeff_killCompl he).symm
    _ = 0 := by simp [hm, hdet]

omit [Fintype I] [DecidableEq I] in
private theorem slot_homogeneous (A : Matrix I J R) (B : Matrix J I R) (i k : I) :
    (slotMatrix A B i k).IsHomogeneous 1 := by
  rw [slot_apply]
  apply IsHomogeneous.sum
  intro j _
  have h := ((isHomogeneous_X R j).C_mul (A i j)).mul (isHomogeneous_C J (B j k))
  simpa only [add_zero] using h

theorem determinant_homogeneous (A : Matrix I J R) (B : Matrix J I R) :
    (slotMatrix A B).det.IsHomogeneous (Fintype.card I) := by
  classical
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro π _
  have hprod : (∏ i, slotMatrix A B (π i) i).IsHomogeneous (Fintype.card I) := by
    simpa using IsHomogeneous.prod univ (fun i => slotMatrix A B (π i) i) (fun _ => 1)
      (fun i _ => slot_homogeneous A B (π i) i)
  simpa only [map_intCast] using hprod.C_mul ((Equiv.Perm.sign π : ℤ) : R)

/-- The complete support consists of squarefree tag monomials of exactly
the exterior degree. This is the repeated-rank-one cancellation needed
before independent Laurent weights may be merged. -/
theorem nonzero_coefficient_squarefree [IsDomain R]
    (A : Matrix I J R) (B : Matrix J I R) (s : J →₀ ℕ)
    (hs : (slotMatrix A B).det.coeff s ≠ 0) :
    s.support.card = Fintype.card I ∧ ∀ j, s j ≤ 1 := by
  classical
  have hdegree : Fintype.card I = ∑ j ∈ s.support, s j :=
    (determinant_homogeneous A B).degree_eq_sum_deg_support (mem_support_iff.mpr hs)
  have hCard : Fintype.card I ≤ s.support.card := by
    by_contra! ht
    exact hs (small_support_coefficient_zero A B s ht)
  have hOnes : ∑ i ∈ s.support, (1 : ℕ) = s.support.card := by simp
  have hLe (i : J) (hi : i ∈ s.support) : 1 ≤ s i := by
    have h := Finsupp.mem_support_iff.mp hi
    omega
  have hRank : ∀ j, s j ≤ 1 := by
    intro j
    by_contra! hj
    have hMem : j ∈ s.support := Finsupp.mem_support_iff.mpr (by omega)
    have hlt : (∑ i ∈ s.support, (1 : ℕ)) < ∑ i ∈ s.support, s i :=
      Finset.sum_lt_sum hLe ⟨j, hMem, hj⟩
    rw [hOnes] at hlt
    omega
  have hSum : (∑ i ∈ s.support, s i) = ∑ i ∈ s.support, (1 : ℕ) := by
    apply sum_congr rfl
    intro i hi
    exact le_antisymm (hRank i) (hLe i hi)
  rw [hSum, hOnes] at hdegree
  exact ⟨hdegree.symm, hRank⟩

end
end EPI.Polar.IndependentSlots
