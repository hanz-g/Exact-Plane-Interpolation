import EPIActualSiteLinearHomOverMap
import EPIActualOpenNativeHomRestrictionScalars

/-! Restriction of the actual site-Hom section under the native geometric
over-open equivalence, with the smaller true open arrow and actual
section-ring restriction. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualOpenDualFrame
universe u
variable {X : Scheme.{u}} (M N : X.Modules) {U V : X.Opens}

/-- The two genuine restrictions, combined according to Mathlib's open
over-equivalences and the actual geometric inclusion. The left and right
are sheaves of modules on the very same smaller open scheme. -/
def nativeOpenRestrictComparison (f : V ⟶ U) :
    (M.restrict U.ι).restrict (X.homOfLE (leOfHom f)) ≅ M.restrict V.ι :=
  ((restrictFunctor (X.homOfLE (leOfHom f))).mapIso
      ((Scheme.Modules.overFunctorEquiv U).app M)).symm ≪≫
    ((Scheme.Modules.overMapCompOverEquiv f).app (M.over U)).symm ≪≫
    (Scheme.Modules.overEquiv V).functor.mapIso
      ((SheafOfModules.overFunctorMap X.ringCatSheaf f).app M) ≪≫
    (Scheme.Modules.overFunctorEquiv V).app M

/-- The map on native sections is restriction of the morphism along the
actual smaller-open map, conjugated by the comparison above. -/
def nativeOpenHomRestrict (f : V ⟶ U) (φ : M.restrict U.ι ⟶ N.restrict U.ι) :
    M.restrict V.ι ⟶ N.restrict V.ι :=
  (nativeOpenRestrictComparison M f).homCongr (nativeOpenRestrictComparison N f)
    ((restrictFunctor (X.homOfLE (leOfHom f))).map φ)

private theorem mapOverNative_naturality (f : V ⟶ U) (φ : M.over U ⟶ N.over U) :
    (Scheme.Modules.overEquiv V).functor.map
        ((SheafOfModules.overMap X.ringCatSheaf f).map φ) =
      ((Scheme.Modules.overMapCompOverEquiv f).app (M.over U)).symm.homCongr
        ((Scheme.Modules.overMapCompOverEquiv f).app (N.over U)).symm
        ((restrictFunctor (X.homOfLE (leOfHom f))).map
          ((Scheme.Modules.overEquiv U).functor.map φ)) := by
  let d := Scheme.Modules.overMapCompOverEquiv f
  let p := (Scheme.Modules.overEquiv V).functor.map
    ((SheafOfModules.overMap X.ringCatSheaf f).map φ)
  let q := (restrictFunctor (X.homOfLE (leOfHom f))).map
    ((Scheme.Modules.overEquiv U).functor.map φ)
  let dM := d.app (M.over U)
  let dN := d.app (N.over U)
  let e := dM.homCongr dN
  have h : p ≫ dN.hom = dM.hom ≫ q := d.hom.naturality φ
  have h' : e p = q := by
    change dM.inv ≫ p ≫ dN.hom = q
    exact (congrArg (fun k => dM.inv ≫ k) h).trans (dM.inv_hom_id_assoc q)
  change p = e.symm q
  exact (e.symm_apply_apply p).symm.trans (congrArg (fun k => e.symm k) h')

/-- Genuine coherence: the site Hom restriction is the native geometric
restriction on the same open subschemes. -/
theorem siteLinearHomNativeOpenEquiv_restrict (f : V ⟶ U)
    (s : (M.val.linearHom N).obj.obj (op U)) :
    siteLinearHomNativeOpenEquiv M N V ((M.val.linearHom N).obj.map f.op s) =
      nativeOpenHomRestrict M N f (siteLinearHomNativeOpenEquiv M N U s) := by
  let φ := SheafOfModules.linearHomObjEquiv M N U s
  let aU := (Scheme.Modules.overFunctorEquiv U).app M
  let bU := (Scheme.Modules.overFunctorEquiv U).app N
  let aV := (Scheme.Modules.overFunctorEquiv V).app M
  let bV := (Scheme.Modules.overFunctorEquiv V).app N
  let E := (Scheme.Modules.overEquiv U).functor
  let G := (Scheme.Modules.overEquiv V).functor
  let R := restrictFunctor (X.homOfLE (leOfHom f))
  change aV.homCongr bV
      (G.map (SheafOfModules.linearHomObjEquiv M N V ((M.val.linearHom N).obj.map f.op s))) =
    (nativeOpenRestrictComparison M f).homCongr (nativeOpenRestrictComparison N f)
      (R.map (aU.homCongr bU (E.map φ)))
  rw [siteLinearHomObjEquiv_restrict M N f s]
  let μ := SheafOfModules.overFunctorMap X.ringCatSheaf f
  let O := SheafOfModules.overMap X.ringCatSheaf f
  let d := Scheme.Modules.overMapCompOverEquiv f
  change aV.homCongr bV (G.map ((μ.app M).homCongr (μ.app N) (O.map φ))) =
    ((R.mapIso aU).symm ≪≫ (d.app (M.over U)).symm ≪≫ G.mapIso (μ.app M) ≪≫ aV).homCongr
      ((R.mapIso bU).symm ≪≫ (d.app (N.over U)).symm ≪≫ G.mapIso (μ.app N) ≪≫ bV)
      (R.map (aU.homCongr bU (E.map φ)))
  rw [G.map_homCongr]
  have h :
    G.map (O.map φ) =
      (d.app (M.over U)).symm.homCongr (d.app (N.over U)).symm (R.map (E.map φ)) :=
    mapOverNative_naturality M N f φ
  rw [h]
  simp only [Functor.map_homCongr, Iso.homCongr_trans, Equiv.trans_apply,
    ← Iso.homCongr_symm, Equiv.symm_apply_apply]

/-- The same native restriction is semilinear for the actual coefficient
ring map, expressed without transport of typeclass dictionaries. -/
theorem nativeOpenHomRestrict_postScalar (f : V ⟶ U)
    (φ : M.restrict U.ι ⟶ N.restrict U.ι) (r : Γ(X,U)) :
    nativeOpenHomRestrict M N f (φ ≫ (N.restrict U.ι).globalSectionsSmul (U.topIso.inv r)) =
      nativeOpenHomRestrict M N f φ ≫
        (N.restrict V.ι).globalSectionsSmul (V.topIso.inv (X.presheaf.map f.op r)) := by
  have hf : (homOfLE (leOfHom f) : V ⟶ U) = f := Subsingleton.elim _ _
  unfold nativeOpenHomRestrict
  rw [restrictProperOpen_nativeHom_postScalar (leOfHom f), hf]
  simp only [Iso.homCongr_apply, Category.assoc]
  rw [globalSectionsSmul_naturality]

end EPI.ActualOpenDualFrame
