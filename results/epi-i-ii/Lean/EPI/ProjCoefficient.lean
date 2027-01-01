import BiranIIBaseChangedProjGamma
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import BiranIIChartIdealSheaf

/-! Identify the actual arrow from the base and the degree-zero
coefficient homomorphism, before specialization to a Rees grading. -/
namespace EPI.ChartExtension
open BiranII AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {A C : Type u} {σ : Type*} [CommRing A] [CommRing C] [SetLike σ C]
  [AddSubgroupClass σ C] (G : ℕ → σ) [GradedRing G]
  (e : A →+* G 0)

def projection : Proj G ⟶ Spec (.of A) :=
  Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom e)

theorem proj_coefficient :
    projGammaCoeff G e =
      (projection G e).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom := by
  let f : CommRingCat.of A ⟶ CommRingCat.of (G 0) := CommRingCat.ofHom e
  have he : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (projection G e).appTop =
      f ≫ (Scheme.ΓSpecIso _).inv ≫ (Proj.toSpecZero G).appTop := by
    rw [projection,Scheme.Hom.comp_appTop]
    exact (Scheme.ΓSpecIso_inv_naturality_assoc f _).symm
  exact (congrArg CommRingCat.Hom.hom he).symm

theorem proj_weighted (J : Ideal A) :
    schemeExtendedIdeal (X := Proj G) (projGammaCoeff G e) J =
      (Scheme.IdealSheafData.ofIdealTop
        (J.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)).comap (projection G e) := by
  unfold schemeExtendedIdeal
  rw [Scheme.IdealSheafData.comap_ofIdealTop,Ideal.map_map]
  exact congrArg (fun a : A →+* Γ(Proj G, ⊤) => Scheme.IdealSheafData.ofIdealTop (J.map a))
    (proj_coefficient G e)

end
end EPI.ChartExtension
