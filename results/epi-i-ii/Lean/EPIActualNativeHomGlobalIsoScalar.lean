import EPIActualNativeLinearHomGlobalSections
import EPIActualNativeRelativeFrameGluing
import EPIActualNativeLinearHomFrameNaturalSection

/-! A global isomorphism between actual native line modules is a
global scalar frame of their true linear-Hom module. This reads the
scalar in every actual local pair of frames aligned by that same
global iso; there is no choice of branch-dependent normalization. -/
noncomputable section
namespace EPI.ActualNativeHomGlobalIsoScalar
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeSectionSubopenFrame EPI.ActualNativeRelativeFrameGluing
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem native_global_iso_Hom_section_restricts_to_aligned_frame
    {X : Scheme.{u}} (A B : X.Modules) (e : A ≅ B) (U : X.Opens)
    (a : O U.toScheme ≅ A.restrict U.ι) :
    (nativeLinearHomModuleSheaf A B).presheaf.map U.leTop.op
      (nativeGlobalLinearHomSectionsEquiv A B e.hom) =
      nativeLinearHomFrameSection A B U a (a ≪≫ (restrictFunctor U.ι).mapIso e) := by
  apply (nativeLinearHomModuleSectionsEquiv A B U).injective
  rw [nativeGlobalLinearHomSectionsEquiv_restrict]
  change (restrictFunctor U.ι).map e.hom =
    (nativeLinearHomModuleSectionsEquiv A B U)
      ((nativeLinearHomModuleSectionsEquiv A B U).symm
        (a.inv ≫ (a ≪≫ (restrictFunctor U.ι).mapIso e).hom))
  rw [Equiv.apply_symm_apply,Iso.trans_hom,Functor.mapIso_hom,Iso.inv_hom_id_assoc]

theorem actual_native_global_iso_Hom_scalar_basis
    {X : Scheme.{u}} (A B : X.Modules) (hA : HasNativeCofinalFrames A) (e : A ≅ B) :
    BasisOn (nativeLinearHomModuleSheaf A B) ⊤ (nativeGlobalLinearHomSectionsEquiv A B e.hom) := by
  classical
  let H := nativeLinearHomModuleSheaf A B
  let s := nativeGlobalLinearHomSectionsEquiv A B e.hom
  have h (x : X) : ∃ U : X.Opens, x ∈ U ∧ Nonempty (O U.toScheme ≅ A.restrict U.ι) := by
    obtain ⟨U,_,hx,a⟩ := hA ⊤ x (Opens.mem_top x)
    exact ⟨U,hx,a⟩
  choose C hx a using h
  have hC : (⊤ : X.Opens) ≤ ⨆ x : X, C x :=
    fun x _ => Opens.mem_iSup.mpr ⟨x,hx x⟩
  change BasisOn H ⊤ s
  apply actual_native_basis_of_cover H ⊤ s C (fun _ => le_top) hC
  intro x
  let U := C x
  let f := Classical.choice (a x)
  let g := f ≪≫ (restrictFunctor U.ι).mapIso e
  have hs : H.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s =
      nativeLinearHomFrameSection A B U f g :=
    native_global_iso_Hom_section_restricts_to_aligned_frame A B e U f
  rw [hs]
  exact fun V hv => native_linearHom_frame_section_is_basis A B U f g V hv

theorem exists_actual_native_Hom_scalar_in_all_aligned_frames
    {X : Scheme.{u}} (A B : X.Modules) (hA : HasNativeCofinalFrames A)
    (e : A ≅ B) (m : A ⟶ B) :
    ∃ c : Γ(X,⊤), ∀ (U : X.Opens) (a : O U.toScheme ≅ A.restrict U.ι),
      (nativeLinearHomModuleSheaf A B).presheaf.map U.leTop.op
        (nativeGlobalLinearHomSectionsEquiv A B m) =
        X.presheaf.map U.leTop.op c •
          nativeLinearHomFrameSection A B U a (a ≪≫ (restrictFunctor U.ι).mapIso e) := by
  let H := nativeLinearHomModuleSheaf A B
  let s := nativeGlobalLinearHomSectionsEquiv A B e.hom
  let t := nativeGlobalLinearHomSectionsEquiv A B m
  obtain ⟨c,hc⟩ := (actual_native_global_iso_Hom_scalar_basis A B hA e ⊤ le_rfl).surjective t
  have hId : H.presheaf.map (homOfLE (le_rfl : (⊤ : X.Opens) ≤ ⊤)).op s = s := by
    have hj : homOfLE (le_rfl : (⊤ : X.Opens) ≤ ⊤) = 𝟙 (⊤ : X.Opens) := Subsingleton.elim _ _
    rw [hj,op_id]
    exact ConcreteCategory.congr_hom (H.presheaf.map_id _) s
  change c • H.presheaf.map (homOfLE (le_rfl : (⊤ : X.Opens) ≤ ⊤)).op s = t at hc
  rw [hId] at hc
  refine ⟨c,fun U a => ?_⟩
  change H.presheaf.map U.leTop.op t =
    X.presheaf.map U.leTop.op c •
      nativeLinearHomFrameSection A B U a (a ≪≫ (restrictFunctor U.ι).mapIso e)
  rw [← hc, Scheme.Modules.map_smul,
    show H.presheaf.map U.leTop.op s =
      nativeLinearHomFrameSection A B U a (a ≪≫ (restrictFunctor U.ι).mapIso e) from
        native_global_iso_Hom_section_restricts_to_aligned_frame A B e U a]

end EPI.ActualNativeHomGlobalIsoScalar
