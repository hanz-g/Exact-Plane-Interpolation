import EPIPaperISexticOriginalCobleWActualEulerNativeRowCover

/-! The frame-cover hC required by the original W native Hom proof is now supplied by the actual
original Euler row ancestry with its physical horizontal and vertical axes and the true cofinal
first twist frames. Once the actual global p_z and its exact local maps are specified, this
cover has no additional chart or frame existence assumption. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev AData := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev QData (F : AData K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K F
private abbrev PData (F : AData K) (Q : QData K F) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K F Q
private abbrev T (b : Bool) := OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b
private abbrev AChart := originalCobleGammaConormalAChart K
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev j (U : (originalCobleDVRFirstGlued K (v K)).affineOpens) :=
  originalCobleDVRSecondCenterAffineChart K (v K) U

abbrev OriginalCobleWActualEulerFramedIndex (F : AData K) (Q : QData K F) (P : PData K F Q) (d : ℕ) (p : Cell.{u}) :=
  Σ R : OriginalCobleWActualEulerNativeRowChoice K F Q P p.1.down p.2.down,
    OriginalCobleWNativeChosenRowFramedRefinement K (v K) (originalCobleWActualEulerNativeChosenRow K R) d

def originalCobleWActualEulerPhysicalFrameData
    (F : AData K) (Q : QData K F) (P : PData K F Q) (p_z : W K (v K) ⟶ Proj (grade K)) (d : ℕ) (p : Cell.{u})
    (R : OriginalCobleWActualEulerFramedIndex K F Q P d p) :
    OriginalCobleWNativePhysicalCellFrameData K (v K) p_z d p :=
  originalCobleWNativeChosenRowFramedCellData K (v K) p_z d p
    (originalCobleWActualEulerNativeChosenRow K R.1) R.2

theorem original_Coble_W_actual_Euler_framed_physical_cell_cover
    (F : AData K) (Q : QData K F) (P : PData K F Q) (p_z : W K (v K) ⟶ Proj (grade K)) (d : ℕ)
    (hA : pullback.snd (AChart K) (q K)≫p_z=originalCobleDVRActualGammaAFiniteEulerProjection K F Q)
    (hAxis : ∀ (b : Bool) (S : T K b),pullback.snd (j K S.r.U) (q K)≫p_z=
      originalCobleDVRSecondPhysicalAxisChosenProjection K (v K) b S)
    (p : Cell.{u}) :
    C K (v K) p_z p ≤
      ⨆ R : OriginalCobleWActualEulerFramedIndex K F Q P d p,
        (originalCobleWActualEulerPhysicalFrameData K F Q P p_z d p R).physical := by
  let row := fun R : OriginalCobleWActualEulerNativeRowChoice K F Q P p.1.down p.2.down =>
    originalCobleWActualEulerNativeChosenRow K R
  apply original_Coble_W_chosen_native_rows_give_framed_physical_cell_cover K (v K) p_z d p row
  intro x hx
  have hZ : p_z x∈Proj.basicOpen (grade K) (MvPolynomial.X p.2.down : Poly K) :=
    (Scheme.Hom.mem_preimage p_z).mp hx.2
  have hY₀ : originalCobleDVRSecondWToBinaryGamma K (v K) x ∈
      Proj.basicOpen (grade K) (MvPolynomial.X p.1.down : Poly K) :=
    (Scheme.Hom.mem_preimage (originalCobleDVRSecondWToBinaryGamma K (v K))).mp hx.1
  have hY : q K x ∈ (originalCobleStrictTransformIsoSource K).hom ⁻¹ᵁ
      Proj.basicOpen (grade K) (MvPolynomial.X p.1.down : Poly K) := by
    apply (Scheme.Hom.mem_preimage (originalCobleStrictTransformIsoSource K).hom).mpr
    change ((q K) ≫ (originalCobleStrictTransformIsoSource K).hom) x ∈ _ at hY₀
    rw [Scheme.Hom.comp_apply] at hY₀
    exact hY₀
  exact original_Coble_W_actual_Euler_native_row_choices_cover K F Q P p_z hA hAxis
    p.1.down p.2.down x hZ hY

end EPIPaperISexticProj.E0AlgebraicSpecialization
