import BiranIINativeFlatCartesianStructureTop
import BiranIINativeThreeReesStructureSections
import BiranIINativeFlatReesCanonicalProjection
import BiranIISecondRelativeReesProperCore

/-! True origin Rees canonical H⁰ under flat scalar extension, as a thin application of the flat
Cartesian structure top comparison and the actual origin coefficient theorem. -/
namespace BiranII.OriginalFirstMarkedFlatReesHZero
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open BiranII.NativeThreeReesLaurentFraction BiranII.NativeThreeReesStructureSections
open BiranII.NativeFlatReesCanonicalProjection BiranII.NativeFlatCartesianStructureTop
open BiranII.SecondRelativeReesProperCore
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_three_rees_flat_extension_structure_sections
    (k C : Type u) [Field k] [CommRing C]
    (r : base k →+* C) (hr : r.Flat) :
    let J := (origin k).map r
    let G := reesAlgebra.grade J
    Function.Bijective ((Proj.toSpecCoeff (R := C) G).appTop) := by
  intro J G
  let _ : Algebra (base k) C := r.toAlgebra
  let _ : Module.Flat (base k) C := hr
  let X := Proj (grade k)
  let Y := Proj G
  let p : X ⟶ Spec (CommRingCat.of (base k)) := Proj.toSpecCoeff (grade k)
  let q : Y ⟶ Spec (CommRingCat.of C) := Proj.toSpecCoeff G
  let a : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of (base k)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (base k) C))
  let g : Y ⟶ X := Proj.map
    (nativeFlatReesScalarGradedMap (S := C) (origin k))
    (nativeFlatReesScalarGradedIrrelevant (S := C) (origin k))
  have H : IsPullback g q p a :=
    actual_native_flat_rees_canonical_projection_cartesian (S := C) (origin k)
  let _ : IsProper p := second_rees_toSpecCoeff_isProper_of_fg
    (origin k) (MvPolynomial.fg_idealOfVars (Fin 3) k)
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let _ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated p
  let _ : Flat a := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat (base k) C)))
  let _ : IsIso p.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr
    (actual_native_three_rees_structure_global_sections k)
  let hq : IsIso q.appTop :=
    actual_native_flat_cartesian_structure_top_isIso p q a g H
      (isAffineOpen_top _) (isAffineOpen_top _) inferInstance
  exact (ConcreteCategory.isIso_iff_bijective q.appTop).mp hq

end
end BiranII.OriginalFirstMarkedFlatReesHZero
