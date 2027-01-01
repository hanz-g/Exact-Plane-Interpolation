import EPIPaperIBridgeComparisonOldNodeComparison

/-! Pullback of the product with a functional, keeping its value as part of the map -/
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
variable {L T : Y.Modules} (z : 𝟙_ Y.Modules ⟶ L)
    (m : L ⊗ T ≅ 𝟙_ Y.Modules)
open Functor.LaxMonoidal
variable {Q U R : Y.Modules} (f : Q ⟶ U)
open CategoryTheory.Limits
variable (g : Q ⟶ R) (w : T ⟶ 𝟙_ Y.Modules)
local notation "P" => Scheme.Modules.pullback s

def evaluate (h : Q ⟶ U) (w : T ⟶ 𝟙_ Y.Modules) : Q ⊗ T ⟶ U :=
  (h ⊗ₘ w) ≫ (ρ_ U).hom

theorem evaluate_pull :
    μ (P) Q T ≫ (P).map (evaluate f w) =
      evaluate ((P).map f) ((P).map w ≫ (pullbackObjUnitIso s).hom) := by
  have b : μ (P) U (𝟙_ Y.Modules) ≫ (P).map (ρ_ U).hom =
      (P).obj U ◁ (pullbackObjUnitIso s).hom ≫ (ρ_ ((P).obj U)).hom := by
    rw [right_unitality (P) U,pullback_ε,← Category.assoc,← whiskerLeft_comp,
      Iso.hom_inv_id,whiskerLeft_id,Category.id_comp]
  rw [evaluate,evaluate,Functor.map_comp,← Category.assoc,← μ_natural,
    Category.assoc,b,tensorHom_def,tensorHom_def,whiskerLeft_comp]
  simp only [Category.assoc]

theorem evaluate_pre (u : R ⟶ U) :
    g ▷ T ≫ evaluate u w = evaluate (g ≫ u) w := by
  rw [evaluate,evaluate,whiskerRight_comp_tensorHom_assoc]

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
