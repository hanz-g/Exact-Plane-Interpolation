import EPIPaperIBridgeComparisonLiftedTime

/-! Compatibility of a contraction with a section under arbitrary change of base -/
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

def contraction : T ⟶ 𝟙_ Y.Modules :=
  (λ_ T).inv ≫ z ▷ T ≫ m.hom

def pullPair (s : Z ⟶ Y) : (pb s).obj L ⊗ (pb s).obj T ≅ 𝟙_ Z.Modules :=
  Functor.Monoidal.μIso (pb s) L T ≪≫ (pb s).mapIso m ≪≫ pullbackObjUnitIso s

theorem pull_contraction (s : Z ⟶ Y) :
    contraction (take s z) (pullPair m s) =
      (pb s).map (contraction z m) ≫ (pullbackObjUnitIso s).hom := by
  apply (cancel_epi (λ_ ((pb s).obj T)).hom).mp
  rw [contraction,Iso.hom_inv_id_assoc,take,← pullback_ε,
    pullPair,Iso.trans_hom,Iso.trans_hom,Functor.Monoidal.μIso_hom,
    Functor.mapIso_hom,comp_whiskerRight,Category.assoc,μ_natural_left_assoc,
    left_unitality (pb s) T]
  simp only [Category.assoc,← Functor.map_comp_assoc,contraction,Iso.hom_inv_id_assoc]

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
