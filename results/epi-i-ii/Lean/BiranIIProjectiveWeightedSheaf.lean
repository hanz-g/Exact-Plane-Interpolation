import BiranIIProjectiveLineCohomology
import EPIActualSiteTensorPureSection
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Monoidal

/-! Pull the two actual ideal sheaves along their own structural maps.
No Cartier, graph, sign or flatness condition is needed for finiteness. -/
namespace BiranII.ExplicitProjectivity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry MonoidalCategory
noncomputable section
universe u
set_option autoImplicit false
variable {R : Type u} [CommRing R] [IsNoetherianRing R] {Y Z X B : Scheme.{u}}

theorem site_finite (F G : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    [G.IsQuasicoherent] [G.IsFiniteType] :
    (siteTensor F G).IsQuasicoherent ∧ (siteTensor F G).IsFiniteType := by
  let e : F ⊗ G ≅ siteTensor F G := SheafOfModules.tensorUnderlyingIso F G
  have _ : (F ⊗ G).IsFiniteType :=
    SheafOfModules.isFiniteType_tensorObj (R := X.sheaf) (M := F) (N := G)
  exact ⟨(SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e inferInstance,
    SheafOfModules.IsFiniteType.of_iso (R := X.ringCatSheaf) (M := F ⊗ G) (N := siteTensor F G) e⟩

theorem pull_finite (f : X ⟶ Y) (F : Y.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ((Scheme.Modules.pullback f).obj F).IsQuasicoherent ∧
      ((Scheme.Modules.pullback f).obj F).IsFiniteType := by
  exact ⟨inferInstance,inferInstance⟩

theorem weighted_finite [IsLocallyNoetherian X] [IsLocallyNoetherian Z]
    (f : X ⟶ Y) (g : X ⟶ Z) (D : Y.Modules) [D.IsQuasicoherent] [D.IsFiniteType]
    (I : X.IdealSheafData) (J : Z.IdealSheafData) :
    let L := siteTensor ((Scheme.Modules.pullback f).obj D)
      (siteTensor I.sheaf ((Scheme.Modules.pullback g).obj J.sheaf))
    L.IsQuasicoherent ∧ L.IsFiniteType := by
  obtain ⟨u,v⟩ := pull_finite f D
  obtain ⟨w,z⟩ := pull_finite g J.sheaf
  obtain ⟨t,p⟩ := site_finite I.sheaf ((Scheme.Modules.pullback g).obj J.sheaf)
  exact site_finite _ _

end
end BiranII.ExplicitProjectivity
