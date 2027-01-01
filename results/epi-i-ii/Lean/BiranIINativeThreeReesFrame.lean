import BiranIINativeThreeReesThreeOpenPrimitive

/-! A rank-one frame of O(0) on every open and affineness of the three singleton Rees Proj charts. -/
namespace BiranII.NativeThreeReesStructureAcyclic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeThreeReesLaurentFraction BiranII.NativeThreeReesLaurentSections
open BiranII.NativeThreeReesThreeOpenPrimitive
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
def nativeReesFrame (V : (Xr k).Opens) :
    SheafOfModules.unit V.toScheme.ringCatSheaf ≅ (O k).restrict V.ι :=
  (Scheme.Modules.restrictUnitIso V.ι).symm ≪≫
    (Scheme.Modules.restrictFunctor V.ι).mapIso (Proj.unitIsoTwistingSheafZero (grade k))

theorem nativeReesAffineS (i : Fin 3) : IsAffineOpen (S k i) :=
  Proj.isAffineOpen_basicOpen (grade k) _ (denominator_grade k (mS i)) (posS i)


end
end BiranII.NativeThreeReesStructureAcyclic
