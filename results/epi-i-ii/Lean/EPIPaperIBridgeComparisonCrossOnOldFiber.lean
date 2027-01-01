import EPIPaperIBridgeComparisonContractDeterminant

/-! On the old graph the second term vanishes before any choice of local coordinates -/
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

theorem map_tensor_left (s : Z ⟶ Y) (g : L ⟶ R) (h : (pb s).map f = 0) :
    (pb s).map (f ⊗ₘ g) = 0 := by
  apply (cancel_epi (μ (pb s) Q L)).mp
  rw [← μ_natural,h,tensorHom_def]
  simp

theorem join_over (s : Z ⟶ Y) {a b : Q ⟶ U ⊗ L} (h : (pb s).map a = (pb s).map b) :
    (pb s).map (join m a) = (pb s).map (join m b) := by
  have d : (pb s).map (a ▷ T) = (pb s).map (b ▷ T) := by
    apply (cancel_epi (μ (pb s) Q T)).mp
    rw [← μ_natural_left,← μ_natural_left,h]
  rw [join,join,Functor.map_comp,Functor.map_comp _ (b ▷ T),d]

theorem join_cross (s : Z ⟶ Y) (x : 𝟙_ Y.Modules ⟶ Q) (g : Q ⟶ L)
    (h : (pb s).map (x ≫ f) = 0) :
    (pb s).map (join m (cross x f g)) =
      (pb s).map ((f ⊗ₘ contraction (x ≫ g) m) ≫ (ρ_ U).hom) := by
  rw [← join_first]
  apply join_over
  rw [cross,Functor.map_sub,Functor.map_comp _ (λ_ Q).inv,map_tensor_left _ _ _ h,
    CategoryTheory.Limits.comp_zero,sub_zero]

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
