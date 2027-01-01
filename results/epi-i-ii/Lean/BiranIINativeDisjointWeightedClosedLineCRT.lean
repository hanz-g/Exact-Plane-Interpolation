import BiranIINativeClosedFramedLineGlobalEqualizer
import BiranIINativeFiniteSchematicUnionLineInputs

/-! Actual global native line sections on a disjoint weighted closed
roster equal the tuple of actual sections on each genuine closed
subscheme. The comparison is the true closed restriction, not a
surrogate jet tuple. No derived cohomology theorem is asserted. -/
namespace BiranII.NativeDisjointWeightedClosedLineCRT
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedFramedLineGlobalEqualizer
open BiranII.NativeFiniteSchematicUnionLineSectionsInputs
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

private theorem actual_empty_closed_line_sections {X : Scheme.{u}} (M : X.Modules)
    (U : X.Opens) :
    Subsingleton Γ(nativePushPullLine (⊤ : X.IdealSheafData).subschemeι M,U) := by
  let f := (⊤ : X.IdealSheafData).subschemeι
  let N := (pullback f).obj M
  constructor
  intro s t
  change (show Γ(N,f ⁻¹ᵁ U) from s) = (show Γ(N,f ⁻¹ᵁ U) from t)
  apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf
  intro x hx
  exact isEmptyElim x

private theorem closed_tuple_congr
    {X : Scheme.{u}} {ι : Type v} (J : ι → X.IdealSheafData)
    (I I' : X.IdealSheafData) (h : I = I') (a : ∀ i, I ≤ J i) (b : ∀ i, I' ≤ J i)
    (M : X.Modules) (U : X.Opens)
    (hB : Function.Bijective (fun z : Γ(nativePushPullLine I.subschemeι M,U) => fun i =>
      (actualClosedLineRestriction (a i) M).app U z)) :
    Function.Bijective (fun z : Γ(nativePushPullLine I'.subschemeι M,U) => fun i =>
      (actualClosedLineRestriction (b i) M).app U z) := by
  subst I'
  exact hB

theorem actual_native_disjoint_closed_line_sections
    {X : Scheme.{u}} {ι : Type v} [Finite ι] (J : ι → X.IdealSheafData)
    (h : Pairwise (fun i j => J i ⊔ J j = ⊤))
    (M : X.Modules) (hM : HasNativeCofinalFrames M) (U : X.Opens) :
    Function.Bijective (fun z : Γ(nativePushPullLine (⨅ i, J i).subschemeι M,U) => fun i =>
      (actualClosedLineRestriction (iInf_le J i) M).app U z) := by
  let I : X.IdealSheafData := ⊤
  let D := ⨅ i, J i
  let K := I ⊓ D
  let A := nativePushPullLine I.subschemeι M
  let B (i : ι) := nativePushPullLine (J i).subschemeι M
  let T := nativePushPullLine K.subschemeι M
  let a : T ⟶ A := actualClosedLineRestriction (show K ≤ I from inf_le_left) M
  let b (i : ι) : T ⟶ B i :=
    actualClosedLineRestriction ((show K ≤ D from inf_le_right).trans (iInf_le J i)) M
  have hA : Subsingleton Γ(A,U) := actual_empty_closed_line_sections M U
  have hCompat (y : ∀ i, Γ(B i,U)) (i : ι) :
      (actualClosedLineRestriction (show I ≤ I ⊔ J i from le_sup_left) M).app U (0 : Γ(A,U)) =
        (actualClosedLineRestriction (show J i ≤ I ⊔ J i from le_sup_right) M).app U (y i) := by
    have hE : Subsingleton Γ(nativePushPullLine (I ⊔ J i).subschemeι M,U) := by
      change Subsingleton Γ(nativePushPullLine ((⊤ : X.IdealSheafData) ⊔ J i).subschemeι M,U)
      rw [top_sup_eq]
      exact actual_empty_closed_line_sections M U
    exact hE.elim _ _
  have hLift (y : ∀ i, Γ(B i,U)) :
      ∃! z : Γ(T,U), a.app U z = 0 ∧ ∀ i, (b i).app U z = y i :=
    (actual_closed_finite_framed_line_global_equalizer I J h M
      (actual_native_cofinal_closed_frame_inputs M hM) U 0 y).mp (hCompat y)
  have hBij : Function.Bijective (fun z : Γ(T,U) => fun i => (b i).app U z) := by
    constructor
    · intro z z' he
      obtain ⟨t,ht,hu⟩ := hLift (fun i => (b i).app U z)
      have hz : z = t := hu z ⟨hA.elim _ _,fun _ => rfl⟩
      have hz' : z' = t := hu z' ⟨hA.elim _ _,fun i => (congrFun he i).symm⟩
      exact hz.trans hz'.symm
    · intro y
      obtain ⟨z,hz,_hu⟩ := hLift y
      exact ⟨z,funext hz.2⟩
  exact closed_tuple_congr J K D (top_inf_eq D)
    (fun i => (show K ≤ D from inf_le_right).trans (iInf_le J i)) (iInf_le J) M U hBij

theorem actual_weighted_disjoint_power_ideal_product
    {X : Scheme.{u}} {ι : Type v} [Fintype ι] (J : ι → X.IdealSheafData) (n : ι → ℕ)
    (h : Pairwise (fun i j => Disjoint ((J i).support : Set ↥X) ((J j).support : Set ↥X))) :
    (⨅ i, J i ^ n i) = ∏ i, J i ^ n i ∧
    Pairwise (fun i j => J i ^ n i ⊔ J j ^ n j = ⊤) := by
  have hd (i : ι) : ((J i ^ n i).support : Set ↥X) ⊆ ((J i).support : Set ↥X) := by
    by_cases hz : n i = 0
    · rw [hz,pow_zero]
      change (((⊤ : X.IdealSheafData).support : Set ↥X)) ⊆ ((J i).support : Set ↥X)
      rw [Scheme.IdealSheafData.support_top]
      exact Set.empty_subset _
    · rw [Scheme.IdealSheafData.support_pow _ _ hz]
  have hp : Pairwise (fun i j => Disjoint ((J i ^ n i).support : Set ↥X)
      ((J j ^ n j).support : Set ↥X)) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun x hx hy => Set.disjoint_left.mp (h hij) (hd i hx) (hd j hy))
  refine ⟨BiranII.SecondCenterDisjointIdealBaseChange.disjoint_supported_ideal_iInf_eq_product
    (fun i => J i ^ n i) hp,?_⟩
  intro i j hij
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  rw [Scheme.IdealSheafData.support_sup]
  apply SetLike.coe_injective
  exact Set.disjoint_iff_inter_eq_empty.mp (hp hij)

end
end BiranII.NativeDisjointWeightedClosedLineCRT
