import EPIPaperIBridgeComparisonFiberOfDeterminant
import EPIPaperIBridgeComparisonTimeOnOld

/-! The old identification after choosing a marked lift of the ideal -/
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
variable {k : S ⟶ X} {i : Z ⟶ S} {l : S ⟶ Y}
    {d : B ⟶ S} (g : k = l ≫ p) (r : b = i ≫ k)
    {σ : Z ⟶ Y} (e' : b = σ ≫ p)
open CategoryTheory.Limits MonoidalCategory
variable (J : X.IdealSheafData)
    (U : (J.comap k).sheaf ≅ (pb k).obj N)
local notation "G₀" => (J.pullbackSheafHom k ≫ U.hom)
local notation "F₀" => (J.pullbackSheafHom p)

theorem common_slope (c : (J.comap p).IsEffectiveCartier)
    (d : (J.comap k).IsEffectiveCartier) :
    ∃ n : (pb l).obj ((pb p).obj N) ≅ (pb l).obj (J.comap p).sheaf,
      leg g F₀ = G₀ ≫ (via g N).hom ≫ n.hom := by
  obtain ⟨ζ,hζ⟩ := old_quotient g J c d
  refine ⟨(via g N).symm ≪≫ U.symm ≪≫ ζ.symm,?_⟩
  simp only [Iso.trans_hom,Iso.symm_hom,Iso.hom_inv_id_assoc,Category.assoc]
  rw [← hζ,Category.assoc,Iso.hom_inv_id,Category.comp_id]

theorem transport_cross {D : Z.Modules} (d' : (pb i).obj (J.comap k).sheaf ⟶ D) :
    through e r G₀ ≫ (via e N).inv ≫ (via r N).hom ≫ (pb i).map U.inv ≫ d' =
      leg r (J.pullbackSheafHom k) ≫ d' := by
  simp only [through,overMap,leg,Category.assoc,Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc,Functor.map_comp]
  rw [← Functor.map_comp_assoc (pb i) U.hom U.inv,Iso.hom_inv_id,CategoryTheory.Functor.map_id,Category.id_comp]

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
