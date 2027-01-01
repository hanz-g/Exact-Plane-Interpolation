import EPIActualPrincipalScalarGluing
import EPIActualClosedBoundaryFrameProduct

/-! Kernel of actual closed-fibre pullback at a regular global parameter.
All ideals and section maps are those of the same original arrow. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open CategoryTheory.Limits (comp_zero)
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualClosedBoundary
open EPI.SchemeActualIdealTimesModule
open scoped AlgebraicGeometry

namespace EPI.ActualPrincipalSpecialization
universe u
variable {X Z : Scheme.{u}}

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem parameter_dies_on_actual_closed_fibre (i : Z ⟶ X) [IsClosedImmersion i]
    (r : Γ(X,⊤))
    (hPri : ∀ U : X.affineOpens,
      i.ker.ideal U = Ideal.span (Set.singleton (X.presheaf.map U.val.leTop.op r))) :
    i.appTop r = 0 := by
  apply i.mem_ker_sections_iff.mp
  apply i.ker.mem_sections_of_forall_affineOpens
  intro U k
  have hk : k = U.val.leTop := Subsingleton.elim _ _
  rw [hk, hPri U]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- The uniformizer cuts out the kernel on actual sections. The closed
fibre is represented by its genuine immersion i (not a relabelled model).
The two geometric inputs are affine scalar regularity and the affine
principal description of the actual kernel ideal. -/
theorem actual_pullback_section_kernel_iff_dvd
    (i : Z ⟶ X) [IsClosedImmersion i] (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (r : Γ(X,⊤)) (hReg : ∀ U : X.affineOpens, IsRegular (X.presheaf.map U.val.leTop.op r))
    (hPri : ∀ U : X.affineOpens,
      i.ker.ideal U = Ideal.span (Set.singleton (X.presheaf.map U.val.leTop.op r)))
    (s : Γ(M,⊤)) :
    (pullback i).map (M.unitHomEquivTop.symm s) = 0 ↔ ∃ t : Γ(M,⊤), r • t = s := by
  constructor
  · intro ha
    let a : O X ⟶ M := M.unitHomEquivTop.symm s
    have hloc (x : (⊤ : X.Opens)) : ∃ (V : X.Opens) (j : V ⟶ (⊤ : X.Opens)), x.val ∈ V ∧
        ∃ t : Γ(M,V), (M.globalSectionsSmul r).app V t = M.presheaf.map j.op s := by
      obtain ⟨W,_,hxW,⟨e⟩⟩ := hM ⊤ x.val x.property
      obtain ⟨V,hV,hxV,hVW⟩ := exists_isAffineOpen_mem_and_subset hxW
      let U : X.affineOpens := ⟨V,hV⟩
      let eV := restrictNativeFrame M (homOfLE hVW) e
      let one : Γ(O X,V) := (1 : Γ(X,V))
      have hv : a.app V one ∈ productGenerators i.ker M V :=
        pulled_zero_value_mem_actual_ker_product i a ha V eV one
      obtain ⟨c,hc,z,hcz⟩ := hv
      have hc' : c ∈ i.ker.ideal U := (i.ker.sections_eq_ideal U) ▸ hc
      rw [hPri U] at hc'
      let rV : Γ(X,V) := X.presheaf.map V.leTop.op r
      obtain ⟨q,hq⟩ : rV ∣ c := Ideal.mem_span_singleton.mp hc'
      have hOne : a.app V one = M.presheaf.map V.leTop.op s :=
        (unitHomEquivTop_symm_val_app M s V (1 : Γ(X,V))).trans (one_smul _ _)
      refine ⟨V,V.leTop,hxV,q • z,?_⟩
      exact (native_scalar_app_eq_smul M r V (q • z)).trans
        ((mul_smul rV q z).symm.trans
          ((congrArg (fun d : Γ(X,V) => d • z) hq.symm).trans (hcz.trans hOne)))
    obtain ⟨t,ht⟩ := exists_native_scalar_preimage_of_local M hM r hReg ⊤ s hloc
    exact ⟨t,(globalSectionsSmul_app_top_apply M r t).symm.trans ht⟩
  · rintro ⟨t,rfl⟩
    have hmul : M.unitHomEquivTop.symm (r • t) =
        M.unitHomEquivTop.symm t ≫ M.globalSectionsSmul r := by
      apply M.unitHomEquivTop.injective
      rw [Equiv.apply_symm_apply, unitHomEquivTop_comp, Equiv.apply_symm_apply,
        globalSectionsSmul_app_top_apply]
    have hr := parameter_dies_on_actual_closed_fibre i r hPri
    let F := pullback i
    let a : O X ⟶ M := M.unitHomEquivTop.symm t
    let b := M.globalSectionsSmul r
    have hzero : F.map b = 0 :=
      (pullback_map_globalSectionsSmul i M r).trans
        ((congrArg (fun z : Γ(Z,⊤) => (F.obj M).globalSectionsSmul z) hr).trans
          (globalSectionsSmul_zero (F.obj M)))
    exact (congrArg (fun q : O X ⟶ M => F.map q) hmul).trans
      ((F.map_comp a b).trans
        ((congrArg (fun q => F.map a ≫ q) hzero).trans (comp_zero (f := F.map a))))

end EPI.ActualPrincipalSpecialization
