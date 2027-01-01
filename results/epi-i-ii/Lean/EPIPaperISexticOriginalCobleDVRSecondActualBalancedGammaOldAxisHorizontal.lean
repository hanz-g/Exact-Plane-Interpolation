import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaAxisHorizontalGlue
import EPIPaperISexticOriginalCobleDVRSecondActualConormalOldImageRowBasis

/-! The literal actual old quotient line has transition y^4: apply
the actual quotient map p to the same normalized moving Euler rows.
The finite p(M)=y²p(L) follows from its original coefficient in the
actual (tau,g) frame; p(M')=y²p(M) is the verified horizontal
moving conormal class comparison on the entire common Gamma_A. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev E := (originalCobleStrictTransformIsoSource K).hom
private abbrev I := originalCobleDVRSecondCenter K (v K)
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K)).obj (I K).sheaf
private abbrev N : (G K).Modules :=
  (Scheme.Modules.pullback (originalCobleActualStrictTransformInclusion K)).obj
    (originalCobleStrictTransformIdeal K).sheaf
private abbrev p := originalCobleDVRSecondConormalGlobalOldMap K (v K)
private abbrev A₀ := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev Q (A : A₀ K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : A₀ K) (r : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r
variable (A : A₀ K) (r : Q K A) (s : P K A r)
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev J := (I K).ideal (U K A)
private abbrev W := (c K)⁻¹ᵁ (U K A).val
private abbrev Z (b : Bool) := (E K)⁻¹ᵁ
  Proj.basicOpen (grade K) (MvPolynomial.X (if b then 0 else 1 : Fin 2))
private abbrev t (b : Bool) (i : Fin 2) :=
  originalCobleDVRSecondActualBalancedGammaAxisConormalSection K A r s b i
private abbrev ρ := (c K).app (U K A).val
private abbrev y := originalCobleDVRActualGammaAFrameUnitSection K A A.y
private abbrev ybar : Γ(G K,W K A) := ρ K A (y K A)
private abbrev σ := originalCobleDVRSecondActualConormalQuotientStructureRingIso K (v K) (U K A)
private abbrev q := Ideal.Quotient.mk (J K A)

def originalCobleDVRSecondActualBalancedGammaOldAxisSection (b : Bool) : Γ(N K,Z K b) :=
  (p K).app (Z K b) (t K A r s b (if b then 1 else 0))

private theorem hInf (r : Q K A) (b : Bool) : W K A≤Z K b := by
  have h : W K A=Z K true⊓Z K false :=
    original_Coble_DVR_second_actual_GammaA_full_binary_axis_overlap K A r
  cases b
  · exact h.le.trans inf_le_right
  · exact h.le.trans inf_le_left

private abbrev z (b : Bool) (i : Fin 2) : Γ(M K,W K A) :=
  (M K).presheaf.map (homOfLE (hInf K A r b)).op (t K A r s b i)

private theorem actual_old_finite_relation :
    (p K).app (W K A) (z K A r s false 1) =
      (ybar K A)^2 • (p K).app (W K A) (z K A r s false 0) := by
  let _ : Module (Γ(G K,W K A)) Γ(N K,W K A) := inferInstance
  obtain ⟨a,b,_,_⟩ := original_Coble_W_actual_GammaA_prescribed_finite_rows K A r
  let X : ∀ i : Fin 2, OriginalCobleWActualGammaARow K A r i :=
    Fin.cases (motive := fun j => OriginalCobleWActualGammaARow K A r j) a
      (Fin.cases (motive := fun j : Fin 1 => OriginalCobleWActualGammaARow K A r j.succ) b (fun j => Fin.elim0 j))
  let T : OriginalCobleDVRSecondActualBalancedGammaAxisPatch K A r s false := .finite rfl X
  let pair := originalCobleDVRSecondActualGammaAConormalFinitePair K A r
  let x (i : Fin 2) : J K A := ⟨(X i).index.val,(X i).index.property.1⟩
  let old := (p K).app (W K A) (originalCobleDVRSecondActualConormalGPulledSection K (v K) pair)
  have hT (i : Fin 2) : z K A r s false i =
      originalCobleDVRSecondActualNativeConormalClass K (v K) (U K A) (x i) :=
    original_Coble_DVR_second_actual_balanced_Gamma_axis_section_read K A r s T i
  have hX (i : Fin 2) : (x i).val=(X i).right*r.t.val+(X i).left*r.s.val :=
    (X i).index_eq.trans (add_comm _ _)
  have h (i : Fin 2) : (p K).app (W K A) (z K A r s false i) =
      σ K A (q K A (X i).left) • old :=
    (congrArg ((p K).app (W K A)).hom (hT i)).trans
      (original_Coble_DVR_second_actual_old_conormal_image_row_read K (v K)
        pair (x i) (X i).right (X i).left (hX i))
  have h₀ : q K A (X 0).left=1 := (X 0).left_read
  have h₁ : q K A (X 1).left=q K A ((y K A)^2) := (X 1).left_read
  have hσ₀ : σ K A (q K A (X 0).left)=1 :=
    (congrArg (σ K A) h₀).trans (map_one (σ K A))
  have hσ₁ : σ K A (q K A (X 1).left)=(ybar K A)^2 :=
    (congrArg (σ K A) h₁).trans
      ((original_Coble_DVR_second_actual_conormal_quotient_scalar_read K (v K) (U K A)
          ((y K A)^2)).trans (map_pow (ρ K A).hom _ _))
  have H₀ : (p K).app (W K A) (z K A r s false 0)=old :=
    (h 0).trans ((congrArg (· • old) hσ₀).trans (one_smul _ _))
  have H₁ : (p K).app (W K A) (z K A r s false 1)=(ybar K A)^2 • old :=
    (h 1).trans (congrArg (· • old) hσ₁)
  exact H₁.trans (congrArg ((ybar K A)^2 • ·) H₀.symm)

theorem original_Coble_DVR_second_actual_balanced_Gamma_old_axis_horizontal :
    (N K).presheaf.map (homOfLE (hInf K A r true)).op
      (originalCobleDVRSecondActualBalancedGammaOldAxisSection K A r s true) =
      (ybar K A)^4 • (N K).presheaf.map (homOfLE (hInf K A r false)).op
        (originalCobleDVRSecondActualBalancedGammaOldAxisSection K A r s false) := by
  let _ : Module (Γ(G K,W K A)) Γ(M K,W K A) := inferInstance
  let _ : Module (Γ(G K,W K A)) Γ(N K,W K A) := inferInstance
  let f := (p K).app (W K A)
  have hN (b : Bool) : (N K).presheaf.map (homOfLE (hInf K A r b)).op
      (originalCobleDVRSecondActualBalancedGammaOldAxisSection K A r s b) =
      f (z K A r s b (if b then 1 else 0)) :=
    (ConcreteCategory.congr_hom ((p K).mapPresheaf.naturality
      (homOfLE (hInf K A r b)).op) (t K A r s b (if b then 1 else 0))).symm
  have h := original_Coble_DVR_second_actual_balanced_Gamma_axis_horizontal_classes K A r s 1
  have h₁ : f (z K A r s true 1)=(ybar K A)^2 • f (z K A r s false 1) :=
    (congrArg f.hom h).trans (Scheme.Modules.Hom.app_smul (p K) ((ybar K A)^2) _)
  have hpow : (ybar K A)^2*(ybar K A)^2=(ybar K A)^4 := (pow_add _ 2 2).symm
  exact (hN true).trans (h₁.trans (
    (congrArg ((ybar K A)^2 • ·) (actual_old_finite_relation K A r s)).trans (
      (mul_smul _ _ _).symm.trans (
        (congrArg₂ (· • ·) hpow (hN false).symm)))))

end EPIPaperISexticProj.E0AlgebraicSpecialization
