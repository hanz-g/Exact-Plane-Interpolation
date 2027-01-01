import EPIPaperISexticOriginalCobleDVRSecondActualConormalEulerPairNativeBasis
import EPIPaperISexticOriginalCobleWActualEulerNativeRowChoice

/-! For a TRUE chosen complementary first-family axis pair T, use
its literal two normalized native row records to give an actual
rank-two native conormal basis on Gamma. The scale unit, correction,
and both physical row formulas are the existing chosen ancestry data. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualConormalEulerRowLinearBasis
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev I := originalCobleDVRSecondCenter K (v K)
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K)).obj (I K).sheaf
private abbrev T (b : Bool) := OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b
variable (b : Bool) (S : T K b)
private abbrev R := Γ(Y K,S.r.U.val)
private abbrev J := (I K).ideal S.r.U
private abbrev Q := OriginalCobleDVRSecondCentreAffineRing K (v K) S.r.U
private abbrev W := (c K) ⁻¹ᵁ S.r.U.val
private abbrev q := Ideal.Quotient.mk (J K b S)
private abbrev d :=
  (originalCobleDVRSecondPhysicalAxisChosenRead K (v K) b S)
    (originalCobleDVRSecondAxisEulerNumerator K b) * (↑(S.d⁻¹) : Q K b S)
private abbrev δ := ((originalCobleDVRSecondPhysicalAxisChosenRead K (v K) b S) Polynomial.X)^2
variable (X : ∀ i : Fin 2, OriginalCobleWActualOffARow K b S i)

theorem original_Coble_DVR_second_actual_balanced_offA_axis_native_basis :
    Function.Bijective (fun a : Γ(G K,W K b S) × Γ(G K,W K b S) =>
      a.1 • originalCobleDVRSecondActualNativeConormalClass K (v K) S.r.U
        ⟨(X 0).index.val,(X 0).index.property.1⟩ +
      a.2 • originalCobleDVRSecondActualNativeConormalClass K (v K) S.r.U
        ⟨(X 1).index.val,(X 1).index.property.1⟩) := by
  let l : Fin 2 → R K b S := fun i => (X i).right
  let m : Fin 2 → R K b S := fun i => (X i).left
  let Z : Fin 2 → J K b S := fun i => ⟨(X i).index.val,(X i).index.property.1⟩
  have hZ (i : Fin 2) : (Z i).val=l i*S.r.tτ.val+m i*S.r.tg.val :=
    (X i).index_eq.trans (add_comm _ _)
  have hCoeff (i : Fin 2) : (q K b S (l i),q K b S (m i)) =
      EulerConormalRowCoefficients b i (S.a:Q K b S) (d K b S) (δ K b S) := by
    cases b <;> fin_cases i
    · exact Prod.ext (X 0).right_read (X 0).left_read
    · exact Prod.ext (X 1).right_read (X 1).left_read
    · exact Prod.ext (X 0).right_read (X 0).left_read
    · exact Prod.ext (X 1).right_read (X 1).left_read
  exact original_Coble_DVR_second_actual_Euler_native_conormal_pair_basis K (v K)
    S.r b S.a (d K b S) (δ K b S) Z l m hZ hCoeff

end EPIPaperISexticProj.E0AlgebraicSpecialization
