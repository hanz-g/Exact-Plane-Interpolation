import EPIActualClosedBoundaryOpenPullback
import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-! Coefficient readback for the original open-pullback frame: a
native framed map remains multiplication by the actual pulled scalar.
This works for closed arrows as well as open ones, without flatness. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualClosedBoundary
open scoped AlgebraicGeometry

namespace EPI.ActualPullbackOpenFrame
universe u
variable {X Y : Scheme.{u}}

private abbrev O (S : Scheme.{u}) : S.Modules := SheafOfModules.unit S.ringCatSheaf

private theorem actual_pulled_frame_hom (f : X ⟶ Y) (U : Y.Opens)
    (M : Y.Modules) (e : O U.toScheme ≅ M.restrict U.ι) :
    (pullbackOpenFrame f U M e).hom =
      (pullbackUnitIso (morphismRestrict f U)).inv ≫
        (pullback (morphismRestrict f U)).map e.hom ≫
          (restrictPullbackComparison f U).hom.app M := by
  simp [pullbackOpenFrame,restrictPullbackComparison]

/-- The actual coefficient of a native module map in the genuine
pulled-back frames is the pullback of the original coefficient on
the exact inverse-image open. -/
theorem pullbackOpenFrame_scalar_square (f : X ⟶ Y) (U : Y.Opens)
    {A B : Y.Modules} (a : A ⟶ B)
    (eA : O U.toScheme ≅ A.restrict U.ι) (eB : O U.toScheme ≅ B.restrict U.ι)
    (r : Γ(U.toScheme,⊤))
    (h : eA.hom ≫ (restrictFunctor U.ι).map a =
      (O U.toScheme).globalSectionsSmul r ≫ eB.hom) :
    (pullbackOpenFrame f U A eA).hom ≫
        (restrictFunctor (f ⁻¹ᵁ U).ι).map ((pullback f).map a) =
      (O (f ⁻¹ᵁ U).toScheme).globalSectionsSmul ((morphismRestrict f U).appTop r) ≫
        (pullbackOpenFrame f U B eB).hom := by
  let V := f ⁻¹ᵁ U
  let g := morphismRestrict f U
  let P := pullback g
  let C := restrictPullbackComparison f U
  let c : O V.toScheme ⟶ P.obj (O U.toScheme) := (pullbackUnitIso g).inv
  let aU := (restrictFunctor U.ι).map a
  let aV := (restrictFunctor V.ι).map ((pullback f).map a)
  let s := (O V.toScheme).globalSectionsSmul (g.appTop r)
  let t := (O U.toScheme).globalSectionsSmul r
  have hnat : P.map aU ≫ C.hom.app B = C.hom.app A ≫ aV := C.hom.naturality a
  have hp : P.map t = (P.obj (O U.toScheme)).globalSectionsSmul (g.appTop r) :=
    pullback_map_globalSectionsSmul g _ r
  have hc : c ≫ P.map t = s ≫ c :=
    (congrArg (fun b => c ≫ b) hp).trans (globalSectionsSmul_naturality c (g.appTop r)).symm
  rw [actual_pulled_frame_hom f U A eA,actual_pulled_frame_hom f U B eB]
  change (c ≫ P.map eA.hom ≫ C.hom.app A) ≫ aV =
    s ≫ c ≫ P.map eB.hom ≫ C.hom.app B
  calc
    _ = c ≫ P.map (eA.hom ≫ aU) ≫ C.hom.app B := by
      rw [Functor.map_comp]
      simp only [Category.assoc]
      rw [hnat]
    _ = c ≫ P.map (t ≫ eB.hom) ≫ C.hom.app B :=
      congrArg (fun k => c ≫ P.map k ≫ C.hom.app B) h
    _ = (c ≫ P.map t) ≫ P.map eB.hom ≫ C.hom.app B := by
      rw [Functor.map_comp]
      simp only [Category.assoc]
    _ = s ≫ c ≫ P.map eB.hom ≫ C.hom.app B := by
      rw [hc, Category.assoc]

end EPI.ActualPullbackOpenFrame
