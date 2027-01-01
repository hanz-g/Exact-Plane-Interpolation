import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaConormalBiprodIso
import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaPatchTauRead
import EPIPaperISexticOriginalCobleActualBalancedGammaNamedMonomialSection

/-! Under the genuine selected original conormal splitting, the
actual global tau arrow is the literal binary homogeneous pair
(-X^2,Z^2). Compare actual native sections on every original
physical paired patch and then use the actual sheaf equality.
This is the map-level calibration, not just the balanced line type. -/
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
private abbrev τ := originalCobleDVRSecondConormalGlobalTauArrow K (v K)
private abbrev a (i : Fin 2) := originalCobleActualBalancedGammaNamedMonomialSection K 2 i
private abbrev w : Γ(M K,⊤) := (f K A r s 1).app ⊤ (a K 1)-(f K A r s 0).app ⊤ (a K 0)
private abbrev hAxis {b : Bool} (S : C K A r s b) : W K A r s S≤Z K b :=
  original_Coble_DVR_second_actual_balanced_Gamma_patch_le_axis K A r s S
private abbrev cf {b : Bool} (S : C K A r s b) (i : Fin 2) : Γ(G K,W K A r s S) :=
  (E K).appLE (D K (k b)) (W K A r s S) (hAxis K A r s S)
    (Proj.awayToSection (grade K) (MvPolynomial.X (k b))
      (TauCeti.MvPolynomial.awayXRatio (R := K) (k b) i))

private theorem self_ratio {b : Bool} (S : C K A r s b) :
    cf K A r s S (k b)=1 := by
  change (E K).appLE (D K (k b)) (W K A r s S) (hAxis K A r s S)
    (Proj.awayToSection (grade K) (MvPolynomial.X (k b))
      (TauCeti.MvPolynomial.awayXRatio (R := K) (k b) (k b)))=1
  rw [TauCeti.MvPolynomial.awayXRatio_self,map_one,map_one]

private theorem monomial_patch_value {b : Bool} (S : C K A r s b) (i : Fin 2) :
    (f K A r s i).app (W K A r s S)
      ((L K).presheaf.map (W K A r s S).leTop.op (a K i)) =
      (cf K A r s S i)^2 • z K A r s S i := by
  let V := W K A r s S
  let h := hAxis K A r s S
  have h₀ := original_Coble_actual_balanced_Gamma_named_monomial_chart_read K 2 b i V h
  have h₁ := original_Coble_DVR_second_actual_balanced_Gamma_conormal_summand_map_on_chart K A r s
    i b V h ((cf K A r s S i)^2)
  have h₂ := original_Coble_DVR_second_actual_balanced_Gamma_axis_section_read K A r s S i
  exact (congrArg ((f K A r s i).app V).hom h₀).trans
    (h₁.trans (congrArg ((cf K A r s S i)^2 • ·) h₂))

private theorem actual_tau_monomial_agree_on_patch {b : Bool} (S : C K A r s b) :
    (M K).presheaf.map (W K A r s S).leTop.op ((τ K).app ⊤ (1 : Γ(G K,⊤))) =
      (M K).presheaf.map (W K A r s S).leTop.op (w K A r s) := by
  let V := W K A r s S
  let j : V⟶⊤ := V.leTop
  have hτ : (M K).presheaf.map j.op ((τ K).app ⊤ (1 : Γ(G K,⊤))) =
      (τ K).app V (1 : Γ(G K,V)) := by
    have HH := ConcreteCategory.congr_hom ((τ K).mapPresheaf.naturality j.op) (1 : Γ(G K,⊤))
    have h₁ : (O K).presheaf.map j.op (1 : Γ(G K,⊤))=(1 : Γ(G K,V)) :=
      map_one ((G K).presheaf.map j.op).hom
    change (τ K).app V ((O K).presheaf.map j.op (1 : Γ(G K,⊤)))=
      (M K).presheaf.map j.op ((τ K).app ⊤ (1 : Γ(G K,⊤))) at HH
    rw [h₁] at HH
    exact HH.symm
  have hR (i : Fin 2) :
      (M K).presheaf.map j.op ((f K A r s i).app ⊤ (a K i)) =
      (cf K A r s S i)^2 • z K A r s S i :=
    (ConcreteCategory.congr_hom ((f K A r s i).mapPresheaf.naturality j.op) (a K i)).symm.trans
      (monomial_patch_value K A r s S i)
  have hW : (M K).presheaf.map j.op (w K A r s) =
      (cf K A r s S 1)^2 • z K A r s S 1-(cf K A r s S 0)^2 • z K A r s S 0 :=
    (map_sub ((M K).presheaf.map j.op).hom _ _).trans (congrArg₂ (·-·) (hR 1) (hR 0))
  have hPatch := original_Coble_DVR_second_actual_balanced_Gamma_patch_tau_coordinates K A r s S
  have h : (τ K).app V (1 : Γ(G K,V)) =
      (cf K A r s S 1)^2 • z K A r s S 1-(cf K A r s S 0)^2 • z K A r s S 0 := by
    cases b
    · have hSelf : cf K A r s S 1=1 := self_ratio K A r s S
      change (τ K).app V (1 : Γ(G K,V)) =
        z K A r s S 1-(cf K A r s S 0)^2 • z K A r s S 0 at hPatch
      rw [hSelf,one_pow,one_smul]
      exact hPatch
    · have hSelf : cf K A r s S 0=1 := self_ratio K A r s S
      change (τ K).app V (1 : Γ(G K,V)) =
        (cf K A r s S 1)^2 • z K A r s S 1-z K A r s S 0 at hPatch
      rw [hSelf,one_pow,one_smul]
      exact hPatch
  exact hτ.trans (h.trans hW.symm)

theorem original_Coble_DVR_second_actual_balanced_Gamma_global_tau_monomial_section :
    (τ K).app ⊤ (1 : Γ(G K,⊤))=w K A r s := by
  apply TopCat.Presheaf.IsSheaf.section_ext (M K).isSheaf
  intro x hx
  obtain ⟨b,hb⟩ := Opens.mem_iSup.mp
    ((original_Coble_actual_balanced_Gamma_axis_cover K).ge hx)
  obtain ⟨S,hS⟩ := Opens.mem_iSup.mp
    ((original_Coble_DVR_second_actual_balanced_Gamma_paired_axis_patches_cover K A r s b).ge hb)
  exact ⟨W K A r s S,le_top,hS,actual_tau_monomial_agree_on_patch K A r s S⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
