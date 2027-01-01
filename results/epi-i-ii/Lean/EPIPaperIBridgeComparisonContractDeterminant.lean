import EPIPaperIBridgeComparisonTraceOfParameter

/-! Contraction of the first determinant term and its functoriality in the source -/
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

def join (m : L ⊗ T ≅ 𝟙_ Y.Modules) (a : Q ⟶ U ⊗ L) : Q ⊗ T ⟶ U :=
  a ▷ T ≫ (α_ U L T).hom ≫ U ◁ m.hom ≫ (ρ_ U).hom

theorem join_pre (a : U ⟶ R ⊗ L) :
    f ▷ T ≫ join m a = join m (f ≫ a) := by
  rw [join,join,comp_whiskerRight,Category.assoc]

theorem join_first :
    join m ((ρ_ Q).inv ≫ (f ⊗ₘ z)) =
      (f ⊗ₘ contraction z m) ≫ (ρ_ U).hom := by
  rw [tensorHom_def,← rightUnitor_inv_naturality_assoc,← join_pre]
  rw [join,comp_whiskerRight,Category.assoc,associator_naturality_middle_assoc,
    triangle_assoc_comp_right_inv_assoc,contraction,tensorHom_def]
  simp only [whiskerLeft_comp,Category.assoc]

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
