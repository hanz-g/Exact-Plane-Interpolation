import Mathlib.AlgebraicGeometry.Scheme

open AlgebraicGeometry CategoryTheory
namespace EPI.Shared
universe u

/-- Read a composite of affine arrows on their coordinate rings. -/
theorem specMap_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom (g.comp f)) :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm.trans
    (congrArg Spec.map (CommRingCat.ofHom_comp f g).symm)

end EPI.Shared
