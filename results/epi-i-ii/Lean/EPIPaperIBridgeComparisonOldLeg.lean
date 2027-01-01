import EPIPaperIBridgeComparisonPullQuotient
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback

/-! The tautological quotient over the old surface is the natural restriction to the center ideal -/
namespace EPI.Incidence.Coble.TwoWeights.BridgeComparison
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {X Y Z S C B : Scheme.{u}} {p : Y ⟶ X} {s : Z ⟶ Y} {b : Z ⟶ X}
    {v : B ⟶ X} {w : B ⟶ Y} {t : B ⟶ Z} {M N : X.Modules}
local notation "pb" => Scheme.Modules.pullback
variable {A : Y.Modules} (e : b = s ≫ p) (F : (pb p).obj M ⟶ A)
open MonoidalCategory
variable (J : X.IdealSheafData)

theorem ideal_congr {I I' : Z.IdealSheafData} (h : I = I') :
    ∃ z : I.sheaf ≅ I'.sheaf, z.hom ≫ I'.sheafι = I.sheafι := by
  subst I'
  exact ⟨Iso.refl _,Category.id_comp _⟩

abbrev includeI {W : Scheme.{u}} (I : W.IdealSheafData) : I.sheaf ⟶ 𝟙_ W.Modules :=
  I.sheafι

theorem projected {Y X : Scheme.{u}} (p : Y ⟶ X) (I : X.IdealSheafData) :
    I.pullbackSheafHom p ≫ includeI (I.comap p) =
      (pb p).map (includeI I) ≫ (pullbackObjUnitIso p).hom := I.pullbackSheafHom_sheafι p

theorem leg_inclusion :
    leg e (J.pullbackSheafHom p) ≫ (pb s).map (includeI (J.comap p)) ≫
        (pullbackObjUnitIso s).hom = J.pullbackSheafHom b ≫ includeI (J.comap b) := by
  rw [leg,Category.assoc,← Category.assoc ((pb s).map (J.pullbackSheafHom p)),
    ← Functor.map_comp,projected,projected,Functor.map_comp,Category.assoc,
    ← Category.assoc (via e J.sheaf).hom,via_map,Category.assoc,via_unit]

theorem old_quotient (c : (J.comap p).IsEffectiveCartier) (d : (J.comap b).IsEffectiveCartier) :
    ∃ u : (pb s).obj (J.comap p).sheaf ≅ (J.comap b).sheaf,
      leg e (J.pullbackSheafHom p) ≫ u.hom = J.pullbackSheafHom b := by
  have v : (J.comap p).comap s = J.comap b := by rw [e,comap_comp J s p]
  have : IsIso ((J.comap p).pullbackSheafHom s) :=
    isIso_pullbackSheafHom _ _ c (v.symm ▸ d)
  obtain ⟨ζ,hζ⟩ := ideal_congr v
  refine ⟨asIso ((J.comap p).pullbackSheafHom s) ≪≫ ζ,?_⟩
  have a : ζ.hom ≫ includeI (J.comap b) = includeI ((J.comap p).comap s) := hζ
  apply (cancel_mono (includeI (J.comap b))).mp
  rw [Category.assoc (leg e _),Iso.trans_hom,asIso_hom,Category.assoc _ ζ.hom,a,projected]
  exact leg_inclusion e J

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
