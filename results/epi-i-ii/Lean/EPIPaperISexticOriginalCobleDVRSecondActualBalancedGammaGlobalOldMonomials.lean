import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaConormalBiprodIso
import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaOldLineIso
import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaPatchOldCoordinates
import EPIPaperISexticOriginalCobleActualBalancedGammaNamedSquareMultiplication

/-! Under the SAME original native balanced conormal and old line
isomorphisms, the actual quotient map is the literal homogeneous
pair (Z²,X²). Compare the actual square multiplication on all chosen
physical patch frames; restrict to every smaller open and use the
native sheaf equality. No independent splitting or quotient line
is chosen. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev E := (originalCobleStrictTransformIsoSource K).hom
private abbrev c := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev I := originalCobleDVRSecondCenter K (v K)
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K)).obj (I K).sheaf
private abbrev O : (G K).Modules := SheafOfModules.unit (G K).ringCatSheaf
private abbrev L := originalCobleActualBalancedGammaNamedLine K 2
private abbrev A₀ := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev Q (A : A₀ K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : A₀ K) (r : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r
variable (A : A₀ K) (r : Q K A) (s : P K A r)
private abbrev C (b : Bool) := OriginalCobleDVRSecondActualBalancedGammaAxisPatch K A r s b
private abbrev W {b : Bool} (S : C K A r s b) :=
  originalCobleDVRSecondActualBalancedGammaPatchOpen K A r s S
private abbrev z {b : Bool} (S : C K A r s b) (i : Fin 2) :=
  originalCobleDVRSecondActualBalancedGammaPatchClass K A r s S i
private abbrev Z := originalCobleActualBalancedGammaAxisOpen K
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1
private abbrev D (j : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X j)
private abbrev f (i : Fin 2) := originalCobleDVRSecondActualBalancedGammaConormalSummandMap K A r s i

private abbrev N : (G K).Modules :=
  (Scheme.Modules.pullback (originalCobleActualStrictTransformInclusion K)).obj
    (originalCobleStrictTransformIdeal K).sheaf
private abbrev L₄ := originalCobleActualBalancedGammaNamedLine K 4
private abbrev p := originalCobleDVRSecondConormalGlobalOldMap K (v K)
private abbrev g := originalCobleDVRSecondActualBalancedGammaOldLineMap K A r s
private abbrev μ (i : Fin 2) := originalCobleActualBalancedGammaNamedSquareMultiplication K i
private abbrev hAxis {b : Bool} (S : C K A r s b) : W K A r s S≤Z K b :=
  original_Coble_DVR_second_actual_balanced_Gamma_patch_le_axis K A r s S
private abbrev cf {b : Bool} (S : C K A r s b) (i : Fin 2) : Γ(G K,W K A r s S) :=
  (E K).appLE (D K (k b)) (W K A r s S) (hAxis K A r s S)
    (Proj.awayToSection (grade K) (MvPolynomial.X (k b))
      (TauCeti.MvPolynomial.awayXRatio (R := K) (k b) i))
private abbrev l (n : ℤ) (b : Bool) := originalCobleActualBalancedGammaNamedAxisSection K n b
private abbrev q {b : Bool} (S : C K A r s b) : Γ(L K,W K A r s S) :=
  (L K).presheaf.map (homOfLE (hAxis K A r s S)).op (l K 2 b)
private abbrev t (b : Bool) (i : Fin 2) :=
  originalCobleDVRSecondActualBalancedGammaAxisConormalSection K A r s b i

private theorem quotient_agree_on_actual_patch_frame {b : Bool}
    (S : C K A r s b) (i : Fin 2) :
    (f K A r s i≫p K).app (W K A r s S) (q K A r s S) =
      (μ K i.rev≫g K A r s).app (W K A r s S) (q K A r s S) := by
  let V := W K A r s S
  let j : V⟶Z K b := homOfLE (hAxis K A r s S)
  let i₀ : Fin 2 := if b then 1 else 0
  let _ : Module (Γ(G K,V)) Γ(N K,V) := inferInstance
  have hF := original_Coble_DVR_second_actual_balanced_Gamma_conormal_summand_map_on_chart
    K A r s i b V j.le (1:Γ(G K,V))
  rw [one_smul,one_smul] at hF
  have h₀ : (f K A r s i).app V (q K A r s S)=z K A r s S i :=
    hF.trans (original_Coble_DVR_second_actual_balanced_Gamma_axis_section_read K A r s S i)
  have h₁ : (μ K i.rev).app V (q K A r s S)=
      (cf K A r s S i.rev)^2 • (L₄ K).presheaf.map j.op (l K 4 b) :=
    original_Coble_actual_balanced_Gamma_named_square_multiplication_chart_read K i.rev b V j.le
  have h₂ := original_Coble_DVR_second_actual_balanced_Gamma_old_line_map_on_chart
    K A r s b V j.le ((cf K A r s S i.rev)^2)
  have hN : (N K).presheaf.map j.op
      (originalCobleDVRSecondActualBalancedGammaOldAxisSection K A r s b) =
      (p K).app V (z K A r s S i₀) :=
    (ConcreteCategory.congr_hom ((p K).mapPresheaf.naturality j.op) (t K A r s b i₀)).symm.trans
      (congrArg ((p K).app V).hom
        (original_Coble_DVR_second_actual_balanced_Gamma_axis_section_read K A r s S i₀))
  have hR := original_Coble_DVR_second_actual_balanced_Gamma_patch_old_coordinates K A r s S i
  change (p K).app V ((f K A r s i).app V (q K A r s S)) =
    (g K A r s).app V ((μ K i.rev).app V (q K A r s S))
  exact (congrArg ((p K).app V).hom h₀).trans (hR.trans
    ((congrArg ((cf K A r s S i.rev)^2 • ·) hN.symm).trans
      (h₂.symm.trans (congrArg ((g K A r s).app V).hom h₁).symm)))

private theorem original_quotient_summand_map (i : Fin 2) :
    f K A r s i≫p K=μ K i.rev≫g K A r s := by
  let a := f K A r s i≫p K
  let d := μ K i.rev≫g K A r s
  apply Scheme.Modules.hom_ext a d
  intro T
  ext w
  apply TopCat.Presheaf.IsSheaf.section_ext (N K).isSheaf
  intro x hx
  obtain ⟨b,hb⟩ := Opens.mem_iSup.mp
    ((original_Coble_actual_balanced_Gamma_axis_cover K).ge (Opens.mem_top x))
  obtain ⟨S,hS⟩ := Opens.mem_iSup.mp
    ((original_Coble_DVR_second_actual_balanced_Gamma_paired_axis_patches_cover K A r s b).ge hb)
  let V := T⊓W K A r s S
  let j : V⟶T := homOfLE inf_le_left
  let l₀ : V⟶W K A r s S := homOfLE inf_le_right
  let k₀ : W K A r s S⟶Z K b := homOfLE (hAxis K A r s S)
  let hV : V≤Z K b := l₀.le.trans k₀.le
  let q₀ := (L K).presheaf.map l₀.op (q K A r s S)
  have hComp : (L K).presheaf.map (homOfLE hV).op (l K 2 b)=q₀ := by
    have hj : homOfLE hV=l₀≫k₀ := Subsingleton.elim _ _
    exact (congrArg (fun h : V⟶Z K b => (L K).presheaf.map h.op (l K 2 b)) hj).trans
      (ConcreteCategory.congr_hom ((L K).presheaf.map_comp k₀.op l₀.op) _)
  have hB : Function.Surjective (fun r₀ : Γ(G K,V) => r₀ • q₀) := by
    have h := (original_Coble_actual_balanced_Gamma_named_axis_basis K 2 b V hV).surjective
    exact (congrArg (fun q₁ : Γ(L K,V) => Function.Surjective (fun r₀ : Γ(G K,V) => r₀ • q₁)) hComp).mp h
  have hF : a.app V q₀=d.app V q₀ :=
    (ConcreteCategory.congr_hom (a.mapPresheaf.naturality l₀.op) (q K A r s S)).trans
      ((congrArg ((N K).presheaf.map l₀.op).hom (quotient_agree_on_actual_patch_frame K A r s S i)).trans
        (ConcreteCategory.congr_hom (d.mapPresheaf.naturality l₀.op) (q K A r s S)).symm)
  obtain ⟨r₀,hr₀⟩ := hB ((L K).presheaf.map j.op w)
  have hLoc : a.app V ((L K).presheaf.map j.op w)=d.app V ((L K).presheaf.map j.op w) :=
    (congrArg (a.app V).hom hr₀.symm).trans
      ((Scheme.Modules.Hom.app_smul a r₀ q₀).trans
        ((congrArg (r₀ • ·) hF).trans ((Scheme.Modules.Hom.app_smul d r₀ q₀).symm.trans
          (congrArg (d.app V).hom hr₀))))
  refine ⟨V,inf_le_left,Opens.mem_inf.mpr ⟨hx,hS⟩,?_⟩
  exact (ConcreteCategory.congr_hom (a.mapPresheaf.naturality j.op) w).symm.trans
    (hLoc.trans (ConcreteCategory.congr_hom (d.mapPresheaf.naturality j.op) w))

def originalCobleDVRSecondActualBalancedGammaMonomialOldDesc : (L K⊞L K)⟶L₄ K :=
  biprod.desc (μ K 1) (μ K 0)

theorem original_Coble_DVR_second_actual_balanced_Gamma_global_old_is_monomial_pair :
    (originalCobleDVRSecondActualBalancedGammaConormalIso K A r s).hom≫p K =
      originalCobleDVRSecondActualBalancedGammaMonomialOldDesc K≫
        (originalCobleDVRSecondActualBalancedGammaOldLineIso K A r s).hom := by
  rw [original_Coble_DVR_second_actual_balanced_Gamma_conormal_iso_hom,
    original_Coble_DVR_second_actual_balanced_Gamma_old_line_iso_hom]
  change biprod.desc (f K A r s 0) (f K A r s 1)≫p K =
    biprod.desc (μ K 1) (μ K 0)≫g K A r s
  apply biprod.hom_ext'
  · rw [←Category.assoc,biprod.inl_desc,←Category.assoc,biprod.inl_desc]
    exact original_quotient_summand_map K A r s 0
  · rw [←Category.assoc,biprod.inr_desc,←Category.assoc,biprod.inr_desc]
    exact original_quotient_summand_map K A r s 1

end EPIPaperISexticProj.E0AlgebraicSpecialization
