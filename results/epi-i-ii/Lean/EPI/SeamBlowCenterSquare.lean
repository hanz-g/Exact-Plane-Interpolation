import EPI.SeamBlowCenterIsomorphism

/-! A Rees Proj over any affine open is exactly the preimage of that open under the global blowup. -/
namespace EPI.Incidence.Coble.BlowCenter
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {X Y Z : Scheme.{u}} {j k : Ten}
variable {A B : Scheme.{u}} {u₁ : A ⟶ B} {u₂ : A ⟶ X} {f : B ⟶ Z} {g : X ⟶ Z}

theorem open_of_square (H : IsPullback u₁ u₂ f g) [IsOpenImmersion f] :
    IsOpenImmersion u₂ := by
  rw [← H.isoPullback_hom_snd]
  infer_instance

theorem over_range (H : IsPullback u₁ u₂ f g) :
    Set.range u₂ = g ⁻¹' Set.range f := by
  rw [← H.isoPullback_hom_snd,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,
    ← AlgebraicGeometry.Scheme.Pullback.range_snd]
  have t : Function.Surjective H.isoPullback.hom := H.isoPullback.hom.homeomorph.surjective
  rw [Set.range_eq_univ.mpr t,Set.image_univ]

variable (I : Ideal R) (J : X.IdealSheafData) (f₀ : SpecOf R ⟶ X) (q : sheaf I = J.comap f₀)

def place : Rees I ⟶ J.blowup := (reesIso I).hom ≫ J.blowupMapOfEq q

theorem square [Flat f₀] :
    IsPullback (contract I) (place I J f₀ q) f₀ J.blowupToBase := by
  simpa only [Category.id_comp,place] using
    (rees_square I).paste_vert (J.isPullback_blowupMapOfEq_of_flat q)

instance place_open [IsOpenImmersion f₀] : IsOpenImmersion (place I J f₀ q) :=
  open_of_square (square I J f₀ q)

theorem place_range [IsOpenImmersion f₀] :
    Set.range (place I J f₀ q) = J.blowupToBase ⁻¹' Set.range f₀ := over_range (square I J f₀ q)

end
end EPI.Incidence.Coble.BlowCenter
