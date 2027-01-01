import EPIPaperIOriginalBinaryQuadraticMonomialPencil
import EPIPaperIOriginalBinaryEulerTwistedPencilImage
import EPIPaperIOriginalBinaryNormalQuadraticBoundarySigned
import Mathlib.Tactic.FinCases

/-! Paper I Lemma 2.4: the actual monomial axis Euler model and the
nonzero cross quadratic on the actual unit obstruction class. This
is the original geometric Proj calculation, independent of the
abstract finite-dimensional separation argument. -/
namespace EPIPaperI.OriginalBinaryExplicitAxisEulerCross
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticEulerSequence
  (B originalBinaryEulerLeft originalBinaryEulerRight original_binary_quadratic_euler_shortExact)
open EPIPaperI.OriginalBinaryQuadraticMonomialPencil
open EPIPaperI.OriginalBinaryEulerTwistedPencilImage
open EPIPaperI.OriginalBinaryNormalQuadraticBoundaryNaturality
open EPIPaperI.OriginalBinaryNormalQuadraticBoundarySigned
open EPIPaperI.OriginalBinaryNormalBoundaryExact
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (qSection)
open EPI.ProjSignedHomogeneousShift
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u


theorem original_binary_axis_monomial_cover (K : Type u) [Field K] :
    let Q := originalBinaryQuadraticMonomialGrade K
    Proj.basicOpen (G K) (Q 0).1 ⊔ Proj.basicOpen (G K) (Q 2).1 = ⊤ := by
  intro Q
  have hAxis₀ : (Q 0).1 = (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)^2 := by
    have h := original_binary_quadratic_monomial_value K (0 : Fin 3)
    change (Q 0).1 = (MvPolynomial.X (0 : Fin 2))^(2-0) * MvPolynomial.X (1 : Fin 2)^0 at h
    exact h.trans (by simp only [Nat.sub_zero,pow_zero,mul_one])
  have hAxis₂ : (Q 2).1 = (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)^2 := by
    have h := original_binary_quadratic_monomial_value K (2 : Fin 3)
    change (Q 2).1 = (MvPolynomial.X (0 : Fin 2))^(2-2) * MvPolynomial.X (1 : Fin 2)^2 at h
    exact h.trans (by simp only [Nat.sub_self,pow_zero,one_mul])
  rw [hAxis₀,hAxis₂]
  apply top_unique
  rw [← EPIPaperISexticProj.literalOriginalSource_standardCover K]
  apply iSup_le
  intro j
  fin_cases j
  · exact (Proj.basicOpen_pow (G K) (MvPolynomial.X (0 : Fin 2)) 2 (by decide)).symm.le.trans le_sup_left
  · exact (Proj.basicOpen_pow (G K) (MvPolynomial.X (1 : Fin 2)) 2 (by decide)).symm.le.trans le_sup_right

theorem original_binary_explicit_axis_euler_cross_nonzero (K : Type u) [Field K] :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    let Q := originalBinaryQuadraticMonomialGrade K
    let i := originalBinaryEulerLeft K (Q 0).1 (Q 2).1 (Q 0).2 (Q 2).2
    let p := originalBinaryEulerRight K (Q 0).1 (Q 2).1 (Q 0).2 (Q 2).2
    ∃ (hi : i ≫ p = 0) (hN : (ShortComplex.mk i p hi).ShortExact),
      let u₀ : Cohomology (O K) 0 :=
        (cohomologyZeroBaseLinearEquiv K X (O K)).symm
          ((O K).unitHomEquivTop (𝟙 (O K)))
      cohomologyMapBaseLinear K X
        (signedHomogeneousShift (G K) (Q 1).1 (Q 1).2 (-4)) 1
          (cohomologyδBaseLinear K X hN 0 1 rfl u₀) ≠ 0 := by
  intro X overX Q i p
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let m (j : Fin 3) := cohomologyMapBaseLinear K X
    (signedHomogeneousShift (G K) (Q j).1 (Q j).2 (-4)) 1
  let q (j : Fin 3) : Γ(L K 2,⊤) := qSection K (Q j).1 (Q j).2
  have hCov : Proj.basicOpen (G K) (Q 0).1 ⊔ Proj.basicOpen (G K) (Q 2).1 = ⊤ :=
    original_binary_axis_monomial_cover K
  obtain ⟨hi,hN⟩ := original_binary_quadratic_euler_shortExact K
    (Q 0).1 (Q 2).1 (Q 0).2 (Q 2).2 hCov
  have hBasis : LinearIndependent K (fun j : Fin 2 =>
      if j = 0 then Q 0 else Q 2) := original_binary_axis_monomials_independent K
  obtain ⟨hz,hS,hResult⟩ := original_binary_euler_twisted_quotient_exact_pencil K
    (Q 0).1 (Q 2).1 (Q 0).2 (Q 2).2 hCov hBasis
  let δT := originalBinaryNormalBoundary K i p hz hS
  obtain ⟨_,_,hKer,hSpan,_,_,_⟩ := hResult
  have hKer' : δT.ker = Submodule.span K (Set.range (fun j : Fin 2 =>
      if j = 0 then q 0 else q 2)) := hKer.symm.trans hSpan
  have hCross : δT (q 1) ≠ 0 := by
    intro h
    have hm : q 1 ∈ δT.ker := LinearMap.mem_ker.mpr h
    rw [hKer'] at hm
    exact (original_binary_cross_quadratic_not_in_axis_pencil K) hm
  let η₀ : Cohomology (L K (-4)) 1 := originalBinaryNormalObstructionClass K i p hi hN
  have hCrossEta : m 1 η₀ = δT (q 1) :=
    original_binary_normal_quadratic_boundary_signed K i p hi hN hz hS (Q 1).1 (Q 1).2
  let δ₀ := cohomologyδBaseLinear K X hN 0 1 rfl
  let u₀ : Cohomology (O K) 0 :=
    (cohomologyZeroBaseLinearEquiv K X (O K)).symm ((O K).unitHomEquivTop (𝟙 (O K)))
  have hEta : η₀ = δ₀ u₀ := rfl
  refine ⟨hi,hN,?_⟩
  change m 1 (δ₀ u₀) ≠ 0
  exact fun hz' => hCross (hCrossEta.symm.trans
    ((congrArg (m 1) hEta).trans hz'))

end
end EPIPaperI.OriginalBinaryExplicitAxisEulerCross
