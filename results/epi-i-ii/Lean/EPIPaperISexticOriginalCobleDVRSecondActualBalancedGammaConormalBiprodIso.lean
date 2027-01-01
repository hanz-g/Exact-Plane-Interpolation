import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaConormalSummandMaps
import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaPatchRestrictedBasis
import EPIActualNativeBiprodCofinalPairBasisIso

/-! The actual selected original conormal is the binary biproduct of
the two genuine O_Gamma(2) summands. The two globally glued maps keep
their normalized native row values on the same original physical
affines. At every point in every actual open choose a smaller real
affine pair and use its exact restricted row basis. Thus the result
is an actual native module isomorphism, not just equal dimensions
or a product statement about the exceptional scheme W. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Scheme.Modules
open EPI.ActualNativeBiprodCofinalPairBasisIso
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
private abbrev L := originalCobleActualBalancedGammaNamedLine K 2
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
private abbrev f (i : Fin 2) := originalCobleDVRSecondActualBalancedGammaConormalSummandMap K A r s i
private abbrev l (b : Bool) := originalCobleActualBalancedGammaNamedAxisSection K 2 b
private abbrev t (b : Bool) (i : Fin 2) :=
  originalCobleDVRSecondActualBalancedGammaAxisConormalSection K A r s b i

private theorem original_summand_value_on_actual_patch_refinement {b : Bool}
    (S : C K A r s b) (U : (Y K).affineOpens) (h : U≤V₀ K A r s S) (i : Fin 2) :
    let V := (c K)⁻¹ᵁ U.val
    let j : V⟶W₀ K A r s S :=
      (Opens.map (c K).base).map (homOfLE (show U.val≤(V₀ K A r s S).val from h))
    let k : W₀ K A r s S⟶Z K b :=
      homOfLE (original_Coble_DVR_second_actual_balanced_Gamma_patch_le_axis K A r s S)
    (f K A r s i).app V ((L K).presheaf.map (j≫k).op (l K b)) =
      (M K).presheaf.map j.op (z K A r s S i) := by
  intro V j k
  have H := original_Coble_DVR_second_actual_balanced_Gamma_conormal_summand_map_on_chart
    K A r s i b V (j.le.trans k.le) (1 : Γ(G K,V))
  have hJ : homOfLE (j.le.trans k.le)=j≫k := Subsingleton.elim _ _
  rw [one_smul,one_smul,hJ] at H
  have hR := original_Coble_DVR_second_actual_balanced_Gamma_axis_section_read K A r s S i
  have hComp : (M K).presheaf.map (j≫k).op (t K A r s b i) =
      (M K).presheaf.map j.op ((M K).presheaf.map k.op (t K A r s b i)) :=
    ConcreteCategory.congr_hom ((M K).presheaf.map_comp k.op j.op) _
  exact H.trans (hComp.trans (congrArg ((M K).presheaf.map j.op).hom hR))

private theorem actual_conormal_cofinal_pair_basis (T : (G K).Opens) (x : T) :
    ∃ (V : (G K).Opens) (_ : V⟶T),
      x.val∈V ∧ ∃ q : Γ(L K,V),
        Function.Bijective (fun a : Γ(G K,V) => a • q) ∧
        Function.Bijective (fun a : Γ(G K,V)×Γ(G K,V) =>
          a.1 • (f K A r s 0).app V q+a.2 • (f K A r s 1).app V q) := by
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
    original_Coble_actual_balanced_Gamma_named_axis_basis K 2 b V (j.le.trans k.le)
  have hM := original_Coble_DVR_second_actual_balanced_Gamma_patch_restricted_native_basis
    K A r s S U h₀ (c K x.val) hxU
  have hread (i : Fin 2) : (f K A r s i).app V q=(M K).presheaf.map j.op (z K A r s S i) :=
    original_summand_value_on_actual_patch_refinement K A r s S U h₀ i
  have hEq : (fun a : Γ(G K,V)×Γ(G K,V) =>
      a.1 • (f K A r s 0).app V q+a.2 • (f K A r s 1).app V q)=
      (fun a : Γ(G K,V)×Γ(G K,V) =>
        a.1 • (M K).presheaf.map j.op (z K A r s S 0)+
        a.2 • (M K).presheaf.map j.op (z K A r s S 1)) := by
    funext a
    exact congrArg₂ (·+·) (congrArg (a.1 • ·) (hread 0)) (congrArg (a.2 • ·) (hread 1))
  exact ⟨V,homOfLE hT,(Scheme.Hom.mem_preimage _).mpr hxU,q,hL,
    (congrArg Function.Bijective hEq).mpr hM⟩

theorem original_Coble_DVR_second_actual_balanced_Gamma_conormal_biprod_isIso :
    IsIso (biprod.desc (f K A r s 0) (f K A r s 1)) :=
  actual_native_biprod_desc_isIso_of_cofinal_pair_basis (f K A r s 0) (f K A r s 1)
    (actual_conormal_cofinal_pair_basis K A r s)

def originalCobleDVRSecondActualBalancedGammaConormalIso :
    (L K⊞L K)≅M K := by
  let _ : IsIso (biprod.desc (f K A r s 0) (f K A r s 1)) :=
    original_Coble_DVR_second_actual_balanced_Gamma_conormal_biprod_isIso K A r s
  exact asIso (biprod.desc (f K A r s 0) (f K A r s 1))

theorem original_Coble_DVR_second_actual_balanced_Gamma_conormal_iso_hom :
    (originalCobleDVRSecondActualBalancedGammaConormalIso K A r s).hom =
      biprod.desc (f K A r s 0) (f K A r s 1) := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
