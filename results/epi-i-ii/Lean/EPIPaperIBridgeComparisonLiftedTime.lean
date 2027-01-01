import EPIPaperIBridgeComparisonIdealParameterUnit

/-! On the modification the pulled parameter gives the canonical map from the old ideal into the trivial line -/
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
variable {O I : Y.IdealSheafData} (t₀ : 𝟙_ Y.Modules ⟶ I.sheaf)
local notation "oneY" => (𝟙_ Y.Modules)
variable {D : X.IdealSheafData} (a : 𝟙_ X.Modules ≅ D.sheaf) (h : D ≤ J)

def timeMap (p : Y ⟶ X) : oneY ⟶ (J.comap p).sheaf :=
  take p (a.hom ≫ D.sheafHomOfLE h) ≫ J.pullbackSheafHom p

theorem time_natural (p : Y ⟶ X) :
    timeMap J a h p ≫ includeI (J.comap p) =
      (take p a.hom ≫ D.pullbackSheafHom p) ≫ includeI (D.comap p) := by
  have c : D.sheafHomOfLE h ≫ includeI J = includeI D :=
    D.sheafHomOfLE_sheafι h
  rw [timeMap,Category.assoc,projected,take_comp,Category.assoc,
    ← Category.assoc ((pb p).map _),← Functor.map_comp,c,Category.assoc,projected]

theorem time_iso (p : Y ⟶ X) (d : D.IsEffectiveCartier)
    (m : (D.comap p).IsEffectiveCartier) :
    IsIso (take p a.hom ≫ D.pullbackSheafHom p) := by
  have := isIso_pullbackSheafHom _ _ d m
  unfold take
  infer_instance

theorem time_product (p : Y ⟶ X) (d : D.IsEffectiveCartier)
    (m : (D.comap p).IsEffectiveCartier)
    (w : D.comap p = J.comap p * O) :
    ∃ f : ((J.comap p).sheaf ⊗ O.sheaf) ≅ oneY,
      (timeMap J a h p ▷ O.sheaf) ≫ f.hom = (λ_ O.sheaf).hom ≫ includeI O := by
  have c := time_iso a p d m
  have v : (J.comap p * O).IsEffectiveCartier := w ▸ m
  obtain ⟨u,hu⟩ := ideal_congr w
  have hu' : u.hom ≫ includeI (J.comap p * O) = includeI (D.comap p) := hu
  refine product_unit _ v.of_mul_right (asIso (take p a.hom ≫ D.pullbackSheafHom p) ≪≫ u) ?_
  rw [Iso.trans_hom,asIso_hom,Category.assoc _ u.hom,hu',time_natural]

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
