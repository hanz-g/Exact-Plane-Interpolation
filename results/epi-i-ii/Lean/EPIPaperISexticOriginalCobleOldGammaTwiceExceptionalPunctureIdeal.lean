import EPIPaperISexticOriginalCobleOldGammaTwiceExceptionalCutIdeal
import EPIPaperISexticOriginalCobleOldActualCartierProduct

/-! On the actual old marked complement, every genuine individual
exceptional fibre ideal is the unit ideal, not only their aggregate J.
The Γ+2E_i ideal there equals the same native original total F ideal. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev π := originalCobleGluedOldProjection K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev E (i : Fin 10) := originalCobleOldIndividualExceptionalIdeal K i
private abbrev point (i : Fin 10) := originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i)

theorem original_coble_old_J_le_actual_individual_exceptional_ideal (i : Fin 10) :
    J K ≤ E K i := by
  let m := point K i
  let _ : IsClosedImmersion m := by
    change IsClosedImmersion (originalY0MarkedFieldPoint K (originalCobleFinTenOrder i) ≫
      literalSexticOriginalQuotientToPlane K)
    let _ : IsClosedImmersion (originalY0MarkedFieldPoint K (originalCobleFinTenOrder i)) :=
      originalY0MarkedFieldPoint_isClosedImmersion K (originalCobleFinTenOrder i)
    let _ : IsClosedImmersion (literalSexticOriginalQuotientToPlane K) :=
      literalSexticOriginalQuotientToPlane_isClosedImmersion K
    infer_instance
  have hp : originalPointX₀ (originalCobleOldRosterA K i) (originalCobleOldRosterB K i) = m :=
    originalCobleOldMarkedAffineFieldPoint_over_plane K i
  have hc : originalCobleOldCenterIdeal K ≤ m.ker :=
    (iInf_le (fun j : Fin 10 =>
      (originalPointX₀ (originalCobleOldRosterA K j) (originalCobleOldRosterB K j)).ker) i).trans_eq
        (congrArg (fun f => f.ker) hp)
  exact (comap_mono (π K) hc).trans_eq (ker_fst_of_isClosedImmersion m (π K)).symm

theorem original_coble_old_Gamma_twice_exceptional_and_total_eq_on_actual_puncture
    (i : Fin 10) (V : (Y K).affineOpens)
    (hV : V.val ≤ (π K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K) :
    (originalCobleOldGammaTwiceExceptionalIdeal K i).ideal V =
      (((literalSexticOriginalQuotientToPlane K).ker).comap (π K)).ideal V := by
  have hOne : (1 : Γ(Y K,V.val)) ∈ (J K).sections V.val := by
    simpa only [pow_one] using originalCobleOldExceptionalPower_containsOne K 1 V.val hV
  have hJ : (J K).ideal V = ⊤ := Ideal.eq_top_of_isUnit_mem ((J K).ideal V)
    ((congrArg (fun D : Ideal Γ(Y K,V.val) => (1 : Γ(Y K,V.val)) ∈ D)
      ((J K).sections_eq_ideal V)).mp hOne) isUnit_one
  have hE : (E K i).ideal V = ⊤ := top_unique
    (hJ.ge.trans (original_coble_old_J_le_actual_individual_exceptional_ideal K i V))
  have hF := congrArg (fun D : (Y K).IdealSheafData => D.ideal V)
    (originalCobleOld_total_sextic_eq_exceptional_sq_strict K)
  have hProduct :
      (((literalSexticOriginalQuotientToPlane K).ker).comap (π K)).ideal V =
        (J K).ideal V ^ 2 * (originalCobleStrictTransformIdeal K).ideal V := hF
  change (originalCobleStrictTransformIdeal K).ideal V * (E K i).ideal V ^ 2 = _
  rw [hProduct,hE,hJ]
  simp only [Ideal.top_pow,Ideal.mul_top,Ideal.top_mul]

end EPIPaperISexticProj.E0AlgebraicSpecialization
