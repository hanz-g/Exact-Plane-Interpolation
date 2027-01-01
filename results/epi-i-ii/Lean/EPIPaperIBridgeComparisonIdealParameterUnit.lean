import EPIPaperIBridgeComparisonTimeOnOld
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-! A generator of the product of two Cartier ideals identifies one factor with the dual of the other -/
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

theorem product_scalar (O : Y.IdealSheafData) :
    (t₀ ▷ O.sheaf) ≫ sheafMul I O ≫ includeI (I*O) =
      (λ_ O.sheaf).hom ≫ includeI O ≫ t₀ ≫ includeI I := by
  have h : sheafMul I O ≫ includeI (I*O) =
      (includeI I ⊗ₘ includeI O) ≫ (λ_ oneY).hom := sheafMul_sheafι I O
  rw [h,whiskerRight_comp_tensorHom_assoc,tensorHom_def',Category.assoc,
    unitors_equal,rightUnitor_naturality,← unitors_equal,
    ← Category.assoc,leftUnitor_naturality,Category.assoc]

theorem product_unit (hO : O.IsEffectiveCartier)
    (a : oneY ≅ (I*O).sheaf) (ha : a.hom ≫ includeI (I*O) = t₀ ≫ includeI I) :
    ∃ f : (I.sheaf ⊗ O.sheaf) ≅ oneY,
      (t₀ ▷ O.sheaf) ≫ f.hom = (λ_ O.sheaf).hom ≫ includeI O := by
  have : IsIso (sheafMul I O) := isIso_sheafMul I hO
  refine ⟨asIso (sheafMul I O) ≪≫ a.symm,?_⟩
  apply (cancel_mono (a.hom ≫ includeI (I*O))).mp
  rw [Iso.trans_hom,asIso_hom,Iso.symm_hom,Category.assoc,Category.assoc,a.inv_hom_id_assoc,
    product_scalar,ha,Category.assoc]

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
