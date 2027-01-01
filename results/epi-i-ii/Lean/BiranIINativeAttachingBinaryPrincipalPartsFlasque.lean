import BiranIINativeAttachingBinaryProperClosedFinite
import BiranIINativeGenericLinePrincipalPartsLocalZero
import BiranIINativeAttachingBinaryHOneZero
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.Topology.Sheaves.Flasque.Basic

/-! All higher cohomology of the actual retained-label attaching line. The actual
principal-parts cokernel of the generic-point line inclusion is flasque: its sections vanish
near the generic point, hence are supported in a finite set of actual closed points. Extend by
zero and glue along the genuine overlapping opens. With the already flasque middle term, the
true long exact sequence gives H^(n+2)=0 for all signed twists. No algebraic closure and no
affine acyclicity. -/
namespace BiranII.NativeAttachingBinaryPrincipalPartsFlasque
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeAttachingBinaryProjectiveFractions BiranII.NativeStandardProjectivePlaneIntegral
open BiranII.NativeAttachingBinaryProperClosedFinite BiranII.NativeGenericLinePrincipalPartsLocalZero
open BiranII.NativeGenericPointLineResolution BiranII.NativeGenericPointLineFlasque
open BiranII.NativeAttachingBinaryProjectiveForms
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_native_attaching_binary_principalParts_restrictions_surjective
    (k : Type u) [Field k] (M : (Proj (attachingGrading k)).Modules)
    (hM : HasNativeCofinalFrames M) :
    let P := Proj (attachingGrading k)
    let _ : IsIntegral P := actual_native_labelled_coordinate_line_integral (k := k)
    ∀ {U V : P.Opens} (i : V ⟶ U),
      Function.Surjective ((nativeGenericLineResolutionRow M).X₃.presheaf.map i.op) := by
  classical
  intro P overP
  let _ : IsIntegral P := overP
  let Q := (nativeGenericLineResolutionRow M).X₃
  intro U V i s
  by_cases hV : (V : Set P).Nonempty
  · have hηV : genericPoint P ∈ V :=
      ((genericPoint_spec P).mem_open_set_iff V.isOpen).mpr (by
        simpa only [Set.univ_inter] using hV)
    obtain ⟨W,hWV,hηW,hZero⟩ :=
      actual_native_generic_line_principal_parts_zero_near_generic M hM V hηV s
    let K : Set P := (W : Set P)ᶜ
    have hKClosed : IsClosed K := W.isOpen.isClosed_compl
    have hKProper : K ≠ Set.univ := by
      intro he
      have hηK : genericPoint P ∈ K := by rw [he]; exact Set.mem_univ _
      exact hηK hηW
    have hK := actual_native_attaching_binary_proper_closed_finite_closed_points k K hKClosed hKProper
    let C : Set P := (V : Set P) \ (W : Set P)
    have hCfin : C.Finite := hK.1.subset fun _ hx => hx.2
    have hCClosed : IsClosed C := by
      have he : C = ⋃ x ∈ C, ({x} : Set P) := by ext x; simp
      rw [he]
      exact hCfin.isClosed_biUnion fun x hx => hK.2 x hx.2
    let T : P.Opens := U ⊓ ⟨Cᶜ,hCClosed.isOpen_compl⟩
    have hCov : U ≤ V ⊔ T := by
      intro x hx
      by_cases hv : x ∈ V
      · exact Or.inl hv
      · exact Or.inr ⟨hx,fun hc => hv hc.1⟩
    have hRestrZero (B : P.Opens) (hBV : B ≤ V) (hBT : B ≤ T) :
        Q.presheaf.map (homOfLE hBV).op s = 0 := by
      have hBW : B ≤ W := by
        intro x hx
        have hNC : x ∉ C := (hBT hx).2
        by_contra hn
        exact hNC ⟨hBV hx,hn⟩
      have hh : homOfLE hBW ≫ homOfLE hWV = homOfLE hBV := Subsingleton.elim _ _
      rw [← hh,op_comp,Q.presheaf.map_comp_apply,hZero,map_zero]
    let F : TopCat.Sheaf AddCommGrpCat (TopCat.of P) := ⟨Q.presheaf,Q.isSheaf⟩
    let A : Bool → P.Opens := fun q => if q then V else T
    let j : ∀ q : Bool, A q ⟶ U := fun q => match q with
      | false => homOfLE inf_le_left
      | true => i
    let ss : ∀ q : Bool, Γ(Q,A q) := fun q => match q with
      | false => 0
      | true => s
    have hA : U ≤ ⨆ q : Bool, A q := hCov.trans (sup_le (le_iSup A true) (le_iSup A false))
    have hComp : TopCat.Presheaf.IsCompatible Q.presheaf A ss := by
      intro a b
      cases a <;> cases b
      · rfl
      · change Q.presheaf.map (homOfLE (inf_le_left : T ⊓ V ≤ T)).op 0 =
          Q.presheaf.map (homOfLE (inf_le_right : T ⊓ V ≤ V)).op s
        rw [map_zero,hRestrZero (T ⊓ V) inf_le_right inf_le_left]
      · change Q.presheaf.map (homOfLE (inf_le_left : V ⊓ T ≤ V)).op s =
          Q.presheaf.map (homOfLE (inf_le_right : V ⊓ T ≤ T)).op 0
        rw [hRestrZero (V ⊓ T) inf_le_left inf_le_right,map_zero]
      · rfl
    obtain ⟨z,hz,_⟩ : ∃! z : Γ(Q,U), ∀ q : Bool, Q.presheaf.map (j q).op z = ss q :=
      F.existsUnique_gluing' A U j hA ss hComp
    exact ⟨z,hz true⟩
  · refine ⟨0,?_⟩
    apply TopCat.Presheaf.IsSheaf.section_ext Q.isSheaf
    intro x hx
    exact (hV ⟨x,hx⟩).elim

theorem actual_native_attaching_binary_principalParts_isFlasque
    (k : Type u) [Field k] (M : (Proj (attachingGrading k)).Modules)
    (hM : HasNativeCofinalFrames M) :
    let P := Proj (attachingGrading k)
    let _ : IsIntegral P := actual_native_labelled_coordinate_line_integral (k := k)
    ((nativeGenericLineResolutionRow M).X₃).presheaf.IsFlasque := by
  intro P overP
  let _ : IsIntegral P := overP
  refine ⟨?_⟩
  intro U V i
  rw [AddCommGrpCat.epi_iff_surjective]
  exact actual_native_attaching_binary_principalParts_restrictions_surjective k M hM i.unop

theorem actual_native_attaching_binary_higher_zero
    (k : Type u) [Field k] (D : ℤ) (n : ℕ) :
    Subsingleton (Cohomology (Proj.twistingSheaf (attachingGrading k) D) (n+2)) := by
  let P := Proj (attachingGrading k)
  let _ : IsIntegral P := actual_native_labelled_coordinate_line_integral (k := k)
  let O := Proj.twistingSheaf (attachingGrading k) D
  have hO : HasNativeCofinalFrames O :=
    proj_hasNativeCofinalFrames (MvPolynomial.X : AttachingLabels → MvPolynomial AttachingLabels k)
      (baseCoord_degree k) (actual_attaching_coordinate_opens_cover k) D
  let S := nativeGenericLineResolutionRow O
  have hS : S.ShortExact := actual_native_generic_line_resolution_shortExact O hO
  have hF₃ : S.X₃.presheaf.IsFlasque :=
    actual_native_attaching_binary_principalParts_isFlasque k O hO
  have hF₂ : S.X₂.presheaf.IsFlasque := actual_native_generic_line_middle_isFlasque O
  let _ : TopCat.Presheaf.IsFlasque
      ((SheafOfModules.toSheaf P.ringCatSheaf).obj S.X₃).obj := hF₃
  let _ : TopCat.Presheaf.IsFlasque
      ((SheafOfModules.toSheaf P.ringCatSheaf).obj S.X₂).obj := hF₂
  have h₃ : Subsingleton (Cohomology S.X₃ (n+1)) :=
    TauCeti.Topology.subsingleton_H_succ_of_isFlasque (X := P.toTopCat)
      ((SheafOfModules.toSheaf P.ringCatSheaf).obj S.X₃) n
  have h₂ : Subsingleton (Cohomology S.X₂ (n+2)) :=
    TauCeti.Topology.subsingleton_H_succ_of_isFlasque (X := P.toTopCat)
      ((SheafOfModules.toSheaf P.ringCatSheaf).obj S.X₂) (n+1)
  exact subsingleton_cohomology_X₁ hS (n+1) (n+2) rfl h₃ h₂

end
end BiranII.NativeAttachingBinaryPrincipalPartsFlasque
