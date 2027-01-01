import EPIPaperICommonLiftCartierFrame

/-! All section computations on the actual affine image of a parameterization use one ring map. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualIdealRegularFrame EPI.ActualOpenModuleFrame
open EPI.ActualNativePulledIdealGeneratorFrameBasis
open Hartogs BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N : X.Modules} {I : X.IdealSheafData} {U V : X.Opens}

open Copies (SpecOf)
open Hypersurface (principal)
variable {R : Type u} [CommRing R] (g : SpecOf R ⟶ X) [IsOpenImmersion g]


abbrev locus : X.affineOpens :=
  ⟨g ''ᵁ ⊤,(isAffineOpen_top (SpecOf R)).image_of_isOpenImmersion g⟩

def writeRing : R ≃+* Γ(X,(locus g).val) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.symm.trans
    (g.appIso ⊤).commRingCatIsoToRingEquiv.symm

theorem full : ⊤ ≤ g ⁻¹ᵁ (locus g).val := (g.preimage_image_eq ⊤).ge

theorem write_read (x : R) :
    g.appLE (locus g).val ⊤ (full g) (writeRing g x) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv x := by
  have e : g.appLE (locus g).val ⊤ (full g) = (g.appIso ⊤).hom :=
    (g.appIso_hom' ⊤).symm
  rw [e]
  exact (g.appIso ⊤).commRingCatIsoToRingEquiv.apply_symm_apply _

open Scheme.IdealSheafData

theorem on_image {x : R} (p : I.comap g = principal x) :
    I.ideal (locus g) = Ideal.span {writeRing g x} := by
  let A : (SpecOf R).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let q := (g.appIso ⊤).inv.hom
  let a := (Scheme.ΓSpecIso (CommRingCat.of R)).inv x
  have r : (I.comap g).ideal A = Ideal.span {a} := by
    rw [p,principal,BlowCenter.sheaf,ofIdealTop_ideal,Ideal.map_span,Set.image_singleton,
      Ideal.map_span,Set.image_singleton]
    rfl
  have k : (I.comap g).ideal A = (I.ideal (locus g)).comap q :=
    ideal_comap_of_isOpenImmersion I g A
  have h : Function.Surjective q := (ConcreteCategory.bijective_of_isIso (g.appIso ⊤).inv).surjective
  rw [← Ideal.map_comap_of_surjective q h (I.ideal (locus g)),← k,r,
    Ideal.map_span,Set.image_singleton]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.Lift
