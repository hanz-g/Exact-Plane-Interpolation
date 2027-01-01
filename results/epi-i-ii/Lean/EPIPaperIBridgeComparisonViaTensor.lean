import EPIPaperIBridgeComparisonBridgeTrace

/-! Tracking the tensor and evaluation maps under an equality of composite arrows -/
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
open MonoidalCategory Functor.LaxMonoidal
variable {A D E : Y.Modules} {l : S ⟶ Y} {d : B ⟶ S}
    (c : w = t ≫ s) (j : w = d ≫ l)
    (n : (pb l).obj A ≅ (pb l).obj D)
    (z : (pb s).obj E ⟶ 𝟙_ Z.Modules)
    (a : (pb s).obj A ⊗ (pb s).obj E ⟶ (pb s).obj D)

theorem via_tensor (A E : Y.Modules) :
    μ (pb w) A E ≫ (via c (A ⊗ E)).hom =
      ((via c A).hom ⊗ₘ (via c E).hom) ≫ μ (pb t) _ _ ≫ (pb t).map (μ (pb s) A E) := by
  subst w
  rw [via_refl,via_refl,via_refl]
  simpa only [Functor.LaxMonoidal.comp_μ,Category.assoc] using
    (NatTrans.IsMonoidal.tensor (τ := (pullbackComp t s).inv) A E)

theorem move_evaluation {L Q R U T V : Y.Modules} (a : L ⟶ Q) (b : R ⟶ U)
    (v : Q ⟶ T) (z : U ⟶ 𝟙_ Y.Modules) (d : T ⟶ V) :
    (a ⊗ₘ b) ≫ evaluate v z ≫ d = evaluate (a ≫ v ≫ d) (b ≫ z) := by
  rw [evaluate,evaluate,Category.assoc,← rightUnitor_naturality,← Category.assoc,
    tensorHom_comp_tensorHom,← Category.assoc,tensorHom_comp_whiskerRight,Category.assoc]

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
