import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaOldLineMap
import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaOldPatchBasis

/-! Exact old quotient line O_Gamma(4) on the literal original
strict transform. The global native map constructed from p(L) and
p(M') is an iso because its original selected image is a basis on
every smaller real affine neighbourhood. The same old map p and
chosen moving normal rows are retained. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualModulePointwiseLift
open scoped AlgebraicGeometry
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
private abbrev N : (G K).Modules :=
  (Scheme.Modules.pullback (originalCobleActualStrictTransformInclusion K)).obj
    (originalCobleStrictTransformIdeal K).sheaf
private abbrev p := originalCobleDVRSecondConormalGlobalOldMap K (v K)
private abbrev L := originalCobleActualBalancedGammaNamedLine K 4
private abbrev Z := originalCobleActualBalancedGammaAxisOpen K
private abbrev A₀ := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev Q (A : A₀ K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : A₀ K) (r : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r
variable (A : A₀ K) (r : Q K A) (s : P K A r)
private abbrev C (b : Bool) := OriginalCobleDVRSecondActualBalancedGammaAxisPatch K A r s b
private abbrev V₀ {b : Bool} (S : C K A r s b) :=
  originalCobleDVRSecondActualBalancedGammaPatchAffine K A r s S
private abbrev W₀ {b : Bool} (S : C K A r s b) :=
  originalCobleDVRSecondActualBalancedGammaPatchOpen K A r s S
private abbrev z {b : Bool} (S : C K A r s b) (i : Fin 2) :=
  originalCobleDVRSecondActualBalancedGammaPatchClass K A r s S i
private abbrev f := originalCobleDVRSecondActualBalancedGammaOldLineMap K A r s
private abbrev l (b : Bool) := originalCobleActualBalancedGammaNamedAxisSection K 4 b
private abbrev t (b : Bool) (i : Fin 2) :=
  originalCobleDVRSecondActualBalancedGammaAxisConormalSection K A r s b i

theorem original_Coble_DVR_second_actual_balanced_Gamma_old_line_value_on_patch_refinement
    {b : Bool} (S : C K A r s b) (U : (Y K).affineOpens) (h : U≤V₀ K A r s S) :
    let V := (c K)⁻¹ᵁ U.val
    let j : V⟶W₀ K A r s S :=
      (Opens.map (c K).base).map (homOfLE (show U.val≤(V₀ K A r s S).val from h))
    let k : W₀ K A r s S⟶Z K b :=
      homOfLE (original_Coble_DVR_second_actual_balanced_Gamma_patch_le_axis K A r s S)
    (f K A r s).app V ((L K).presheaf.map (j≫k).op (l K b)) =
      (p K).app V ((M K).presheaf.map j.op (z K A r s S (if b then 1 else 0))) := by
  intro V j k
  let i : Fin 2 := if b then 1 else 0
  have H := original_Coble_DVR_second_actual_balanced_Gamma_old_line_map_on_chart
    K A r s b V (j.le.trans k.le) (1 : Γ(G K,V))
  have hJ : homOfLE (j.le.trans k.le)=j≫k := Subsingleton.elim _ _
  rw [one_smul,one_smul,hJ] at H
  have hNat :
      (N K).presheaf.map (j≫k).op
        (originalCobleDVRSecondActualBalancedGammaOldAxisSection K A r s b) =
      (p K).app V ((M K).presheaf.map (j≫k).op (t K A r s b i)) :=
    (ConcreteCategory.congr_hom ((p K).mapPresheaf.naturality (j≫k).op) (t K A r s b i)).symm
  have hComp : (M K).presheaf.map (j≫k).op (t K A r s b i) =
      (M K).presheaf.map j.op ((M K).presheaf.map k.op (t K A r s b i)) :=
    ConcreteCategory.congr_hom ((M K).presheaf.map_comp k.op j.op) _
  have hR := original_Coble_DVR_second_actual_balanced_Gamma_axis_section_read K A r s S i
  exact H.trans (hNat.trans (congrArg ((p K).app V).hom
    (hComp.trans (congrArg ((M K).presheaf.map j.op).hom hR))))

private theorem actual_old_line_cofinal_bases (T : (G K).Opens) (x : T) :
    ∃ (V : (G K).Opens) (_ : V⟶T), x.val∈V ∧ ∃ q : Γ(L K,V),
      Function.Bijective (fun a : Γ(G K,V) => a • q) ∧
      Function.Bijective (fun a : Γ(G K,V) => a • (f K A r s).app V q) := by
  obtain ⟨b,hb⟩ := Opens.mem_iSup.mp
    ((original_Coble_actual_balanced_Gamma_axis_cover K).ge (Opens.mem_top x.val))
  obtain ⟨S,hS⟩ := Opens.mem_iSup.mp
    ((original_Coble_DVR_second_actual_balanced_Gamma_paired_axis_patches_cover K A r s b).ge hb)
  have hx₀ : c K x.val∈(V₀ K A r s S).val :=
    (Scheme.Hom.mem_preimage _).mp (show x.val∈W₀ K A r s S from hS)
  obtain ⟨U,h₀,_,hxU,hT⟩ := originalCobleDVRSecondGamma_common_first_affine_refinement
    K (v K) (V₀ K A r s S) (V₀ K A r s S) T x.val x.property hx₀ hx₀
  let V := (c K)⁻¹ᵁ U.val
  let j : V⟶W₀ K A r s S :=
    (Opens.map (c K).base).map (homOfLE (show U.val≤(V₀ K A r s S).val from h₀))
  let k : W₀ K A r s S⟶Z K b :=
    homOfLE (original_Coble_DVR_second_actual_balanced_Gamma_patch_le_axis K A r s S)
  let q : Γ(L K,V) := (L K).presheaf.map (j≫k).op (l K b)
  have hL : Function.Bijective (fun a : Γ(G K,V) => a • q) :=
    original_Coble_actual_balanced_Gamma_named_axis_basis K 4 b V (j.le.trans k.le)
  have hN := original_Coble_DVR_second_actual_balanced_Gamma_old_patch_restricted_basis
    K A r s S U h₀ (c K x.val) hxU
  have hread := original_Coble_DVR_second_actual_balanced_Gamma_old_line_value_on_patch_refinement K A r s S U h₀
  let i : Fin 2 := if b then 1 else 0
  have hEq : (fun a : Γ(G K,V) => a • (f K A r s).app V q) =
      (fun a : Γ(G K,V) => a • (p K).app V ((M K).presheaf.map j.op (z K A r s S i))) := by
    funext a
    exact congrArg (a • ·) hread
  exact ⟨V,homOfLE hT,(Scheme.Hom.mem_preimage _).mpr hxU,q,hL,
    (congrArg Function.Bijective hEq).mpr hN⟩

private theorem actual_old_line_cofinal_bijective (T : (G K).Opens) (x : T) :
    ∃ (V : (G K).Opens) (_ : V⟶T), x.val∈V ∧ Function.Bijective ((f K A r s).app V) := by
  obtain ⟨V,j,hx,q,hL,hN⟩ := actual_old_line_cofinal_bases K A r s T x
  refine ⟨V,j,hx,?_⟩
  let m := f K A r s
  constructor
  · intro x₀ x₁ h
    obtain ⟨a,rfl⟩ := hL.surjective x₀
    obtain ⟨b,rfl⟩ := hL.surjective x₁
    have h' : a • m.app V q=b • m.app V q :=
      (Scheme.Modules.Hom.app_smul m a q).symm.trans (h.trans (Scheme.Modules.Hom.app_smul m b q))
    exact congrArg (· • q) (hN.injective h')
  · intro x₀
    obtain ⟨a,ha⟩ := hN.surjective x₀
    exact ⟨a • q,(Scheme.Modules.Hom.app_smul m a q).trans ha⟩

theorem original_Coble_DVR_second_actual_balanced_Gamma_old_line_isIso :
    IsIso (f K A r s) := by
  let m := f K A r s
  have hloc := actual_old_line_cofinal_bijective K A r s
  have hi : ∀ U : (G K).Opens, Function.Injective (m.app U) :=
    native_app_injective_of_locally_injective m (fun U x => by
      obtain ⟨V,j,hx,hB⟩ := hloc U x
      exact ⟨V,j,hx,hB.injective⟩)
  obtain ⟨e,he⟩ : ∃ e : L K≅N K, e.hom≫𝟙 (N K)=m :=
    native_iso_of_mutual_local_image m (𝟙 (N K)) hi (fun U => by
      intro a b hab
      simpa only [Hom.id_app,ConcreteCategory.id_apply] using hab)
      (fun U s₀ x => ⟨U,𝟙 U,x.property,m.app U s₀,by
        change m.app U s₀=(N K).presheaf.map (𝟙 U).op (m.app U s₀)
        rw [op_id]
        exact (ConcreteCategory.congr_hom ((N K).presheaf.map_id (op U)) (m.app U s₀)).symm⟩)
      (fun U s₀ x => by
        obtain ⟨V,j,hx,hB⟩ := hloc U x
        obtain ⟨t₀,ht⟩ := hB.surjective ((N K).presheaf.map j.op
          (Scheme.Modules.Hom.app (X := G K) (𝟙 (N K)) U s₀))
        exact ⟨V,j,hx,t₀,ht⟩)
  have hm : e.hom=m := (Category.comp_id e.hom).symm.trans he
  exact (congrArg (fun a : L K⟶N K => IsIso a) hm).mp (Iso.isIso_hom e)

def originalCobleDVRSecondActualBalancedGammaOldLineIso : L K≅N K := by
  let _ : IsIso (f K A r s) := original_Coble_DVR_second_actual_balanced_Gamma_old_line_isIso K A r s
  exact asIso (f K A r s)

theorem original_Coble_DVR_second_actual_balanced_Gamma_old_line_iso_hom :
    (originalCobleDVRSecondActualBalancedGammaOldLineIso K A r s).hom=f K A r s := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
