import BiranIINativeMatrixMovedMatchingBlock
import BiranIINativeMatrixMovedMatchingMinimum
import EPI.RankLocus
import Mathlib.Algebra.Polynomial.Roots

/-! The genuine original matching space has the exact fixed signed
corner minimum on a dense principal matrix open. Here the entire
polynomial block is the true original jet/seam matrix; no abstract
rank-readback assumption is added. Any smaller dimension elsewhere
would give a larger nonzero minor, whose nonempty locus intersects
the true big cell, contradicting its universal lower bound. -/
namespace BiranII.NativeMatrixMovedMatchingRankOpen
open BiranII BiranII.NativeMatrixMovedJetRows BiranII.NativeMatrixMovedTraceInvariants
open BiranII.NativeMatrixMovedMatchingBlock BiranII.NativeMatrixMovedMatchingMinimum
open Module LinearMap EPIShared.MarkedRankOpen
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u v w z z'
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {J : ι → Type w}
variable [∀ i,Fintype (J i)]
variable {V : Type z} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
variable {B : Type z'} [Fintype B]

def motionBigCellPolynomial : MotionRing k ι :=
  ∏ i : ι, MvPolynomial.X (i,1,0) *
    (MvPolynomial.X (i,0,0)*MvPolynomial.X (i,1,1)-
      MvPolynomial.X (i,0,1)*MvPolynomial.X (i,1,0))

omit [IsAlgClosed k] [CharZero k] [DecidableEq ι] in
theorem actual_motion_big_cell_polynomial_iff (q : MotionVariable ι → k) :
    MvPolynomial.eval q (motionBigCellPolynomial (k := k) (ι := ι)) ≠ 0 ↔
      originalMotionBigCell q := by
  simp only [motionBigCellPolynomial,map_prod,map_mul,map_sub,MvPolynomial.eval_X,
    Finset.prod_ne_zero_iff,Finset.mem_univ,forall_true_left,mul_ne_zero_iff,originalMotionBigCell]

/- A line between two actual coefficient points meets both nonzero loci. This uses ordinary
univariate root finiteness only, not a multivariate function-extensionality library. -/
omit [IsAlgClosed k] [Fintype ι] [DecidableEq ι] in
private theorem exists_motion_eval_both_ne_zero
    (f g : MotionRing k ι) (qF qG : MotionVariable ι → k)
    (hf : MvPolynomial.eval qF f ≠ 0) (hg : MvPolynomial.eval qG g ≠ 0) :
    ∃ q : MotionVariable ι → k, MvPolynomial.eval q f ≠ 0 ∧ MvPolynomial.eval q g ≠ 0 := by
  let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  let path (a : MotionVariable ι) : Polynomial k :=
    Polynomial.C (qF a) + Polynomial.X * Polynomial.C (qG a - qF a)
  let F : Polynomial k := MvPolynomial.eval₂Hom Polynomial.C path f
  let G : Polynomial k := MvPolynomial.eval₂Hom Polynomial.C path g
  have hEval (t : k) (P : MotionRing k ι) :
      (MvPolynomial.eval₂Hom Polynomial.C path P).eval t =
        MvPolynomial.eval (fun a => qF a+t*(qG a-qF a)) P := by
    change ((Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C path)) P = _
    rw [MvPolynomial.comp_eval₂Hom]
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id k := by
      ext a
      simp
    rw [hC]
    have hp : (fun a => (Polynomial.evalRingHom t) (path a)) =
        (fun a => qF a+t*(qG a-qF a)) := by
      funext a
      simp [path]
    rw [hp]
    rfl
  have hF0 : F.eval 0 ≠ 0 := by
    change (MvPolynomial.eval₂Hom Polynomial.C path f).eval 0 ≠ 0
    rw [hEval]
    simpa only [zero_mul,add_zero] using hf
  have hG1 : G.eval 1 ≠ 0 := by
    change (MvPolynomial.eval₂Hom Polynomial.C path g).eval 1 ≠ 0
    rw [hEval]
    have hp : (fun a => qF a+(1:k)*(qG a-qF a)) = qG := by
      funext a
      ring
    rw [hp]
    exact hg
  have hF : F ≠ 0 := fun he => hF0 (by rw [he,Polynomial.eval_zero])
  have hG : G ≠ 0 := fun he => hG1 (by rw [he,Polynomial.eval_zero])
  have hFG : F*G ≠ 0 := mul_ne_zero hF hG
  have hExists : ∃ t : k,(F*G).eval t ≠ 0 := by
    by_contra! h
    apply hFG
    apply Polynomial.funext
    intro t
    simpa using h t
  obtain ⟨t,ht⟩ := hExists
  rw [Polynomial.eval_mul] at ht
  obtain ⟨htF,htG⟩ := mul_ne_zero_iff.mp ht
  change (MvPolynomial.eval₂Hom Polynomial.C path f).eval t ≠ 0 at htF
  change (MvPolynomial.eval₂Hom Polynomial.C path g).eval t ≠ 0 at htG
  rw [hEval] at htF htG
  exact ⟨fun a => qF a+t*(qG a-qF a),htF,htG⟩

theorem actual_original_matrix_matching_dense_minimum
    (b : Module.Basis B k V) (d : ι → ℕ)
    (n : ∀ i, J i → ℕ) (p : ∀ i, J i → k × k)
    (r : ∀ i, V →ₗ[k] Layer k (d i)) [DecidableEq (MatchingColumn B d)] :
    ∃ (q₀ : MotionVariable ι → k) (δ : MotionRing k ι),
      originalMotionBigCell q₀ ∧ MvPolynomial.eval q₀ δ ≠ 0 ∧
      Dense (PrimeSpectrum.basicOpen δ : Set (PrimeSpectrum (MotionRing k ι))) ∧
      bestCorner (outerCount r) (fun i => (fixedTraceCodim d n p i : ℤ))
        Finset.univ ∅ ((matrixMovedSeamDim d n p r q₀ : ℤ) - ∑ i,(fixedTraceBeta d n p i : ℤ)) ∧
      (∀ q : MotionVariable ι → k,
        matrixMovedSeamDim d n p r q₀ ≤ matrixMovedSeamDim d n p r q) ∧
      (∀ q : MotionVariable ι → k, MvPolynomial.eval q δ ≠ 0 →
        originalMotionBigCell q ∧ matrixMovedSeamDim d n p r q =
          matrixMovedSeamDim d n p r q₀) := by
  classical
  let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨q₀,hq₀,hBest,hMin⟩ := actual_original_matrix_matching_minimum_on_big_cell d n p r
  let M := universalMotionMatchingMatrix b d n p r
  let D := Fintype.card (MatchingColumn B d)
  let rank₀ := (M.map (MvPolynomial.eval q₀)).rank
  have hSum (q : MotionVariable ι → k) :
      (M.map (MvPolynomial.eval q)).rank + matrixMovedSeamDim d n p r q = D := by
    have e := (actual_motion_matching_matrix_kernel_equiv b d n p r q).finrank_eq
    have h := (M.map (MvPolynomial.eval q)).mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin] at h
    change Module.finrank k (ker ((M.map (MvPolynomial.eval q)).mulVecLin)) =
      matrixMovedSeamDim d n p r q at e
    rw [e,Module.finrank_fintype_fun_eq_card] at h
    exact h
  have hWitness : rank₀ ≤ (M.map (MvPolynomial.eval q₀)).rank := le_rfl
  obtain ⟨rows,cols,hδ₀⟩ := (EPIShared.MarkedRankOpen.le_rank_iff_minor M (MvPolynomial.eval q₀)).mp hWitness
  let δ₀ := (M.submatrix rows cols).det
  let hpoly := motionBigCellPolynomial (k := k) (ι := ι)
  have hpoly₀ : MvPolynomial.eval q₀ hpoly ≠ 0 :=
    (actual_motion_big_cell_polynomial_iff q₀).mpr hq₀
  let δ := δ₀*hpoly
  have hδ : MvPolynomial.eval q₀ δ ≠ 0 := by
    change MvPolynomial.eval q₀ (δ₀*hpoly) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hδ₀ hpoly₀
  have hGlobal (q : MotionVariable ι → k) :
      matrixMovedSeamDim d n p r q₀ ≤ matrixMovedSeamDim d n p r q := by
    by_contra! hlt
    have hr : rank₀+1 ≤ (M.map (MvPolynomial.eval q)).rank := by
      have h₀ := hSum q₀
      have hq := hSum q
      change rank₀ + matrixMovedSeamDim d n p r q₀ = D at h₀
      omega
    obtain ⟨rows',cols',hminor⟩ := (EPIShared.MarkedRankOpen.le_rank_iff_minor M (MvPolynomial.eval q)).mp hr
    let Δ := (M.submatrix rows' cols').det
    obtain ⟨q',hminor',hpoly'⟩ :=
      exists_motion_eval_both_ne_zero Δ hpoly q q₀ hminor hpoly₀
    have hbig := (actual_motion_big_cell_polynomial_iff q').mp hpoly'
    have hr' := EPIShared.MarkedRankOpen.rank_ge_of_mapped_minor_ne_zero M rows' cols' (MvPolynomial.eval q') hminor'
    have hmin := hMin q' hbig
    have h₀ := hSum q₀
    have hq'' := hSum q'
    change rank₀ + matrixMovedSeamDim d n p r q₀ = D at h₀
    omega
  let pt : PrimeSpectrum (MotionRing k ι) :=
    ⟨RingHom.ker (MvPolynomial.eval q₀),RingHom.ker_isPrime _⟩
  have hmem : pt ∈ PrimeSpectrum.basicOpen δ := by
    apply (PrimeSpectrum.mem_basicOpen δ pt).mpr
    exact hδ
  refine ⟨q₀,δ,hq₀,hδ,(PrimeSpectrum.basicOpen δ).isOpen.dense ⟨pt,hmem⟩,hBest,hGlobal,?_⟩
  intro q hq
  change MvPolynomial.eval q (δ₀*hpoly) ≠ 0 at hq
  rw [map_mul] at hq
  obtain ⟨hminor,hpolyq⟩ := mul_ne_zero_iff.mp hq
  have hbig := (actual_motion_big_cell_polynomial_iff q).mp hpolyq
  have hr := EPIShared.MarkedRankOpen.rank_ge_of_mapped_minor_ne_zero M rows cols (MvPolynomial.eval q) hminor
  have h₀ := hSum q₀
  have hqsum := hSum q
  have hlow := hGlobal q
  change rank₀ + matrixMovedSeamDim d n p r q₀ = D at h₀
  exact ⟨hbig,by omega⟩

end
end BiranII.NativeMatrixMovedMatchingRankOpen
