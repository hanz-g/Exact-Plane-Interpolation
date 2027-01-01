import EPIPaperIBridgeComparisonCrossOnOldFiber

/-! Compare the two quotient maps at every point where a bridge meets the old surface -/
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
    (G : (pb k).obj M ⟶ (pb k).obj N)
    (n : (pb l).obj ((pb p).obj N) ≅ (pb l).obj A)

def overMap : (pb b).obj M ⟶ (pb b).obj N :=
  leg r G ≫ (via r N).inv

def inFiber {M' N' : Y.Modules} (c : w = t ≫ s)
    (j : (pb s).obj M' ≅ (pb s).obj N') :
    (pb w).obj M' ≅ (pb w).obj N' :=
  via c M' ≪≫ (pb t).mapIso j ≪≫ (via c N').symm

theorem restrict_over (a : v = t ≫ b) (f : d = t ≫ i) (y : v = d ≫ k) :
    (via a M).hom ≫ (pb t).map (overMap r G) = overMap y G ≫ (via a N).hom := by
  apply (cancel_mono ((pb t).map (via r N).hom)).mp
  rw [Category.assoc (via a M).hom,← Functor.map_comp,overMap,Category.assoc,Iso.inv_hom_id,
    Category.comp_id,leg_comp r G a f y,Category.assoc,via_assoc r a f y,overMap,Category.assoc,
    Iso.inv_hom_id_assoc]

theorem leg_on_old (slope : leg g F = G ≫ (via g N).hom ≫ n.hom)
    (a : v = t ≫ b) (c : w = t ≫ s) (f : d = t ≫ i) (j : w = d ≫ l)
    (u : v = w ≫ p) (y : v = d ≫ k) :
    (via a M).hom ≫ (pb t).map (leg e F) =
      (via a M).hom ≫ (pb t).map (overMap r G) ≫
        (via a N).inv ≫ (via u N).hom ≫ (inFiber j n).hom ≫ (via c A).hom := by
  rw [leg_comp e F a c u,← Category.assoc (via a M).hom,restrict_over r G a f y,
    Category.assoc,Iso.hom_inv_id_assoc]
  apply (cancel_mono (via c A).inv).mp
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  apply (cancel_mono (via j A).hom).mp
  rw [← leg_comp g F y j u,slope,Functor.map_comp,Functor.map_comp,← Category.assoc,
    ← leg,← Category.assoc _ ((pb d).map (via g N).hom),inFiber,
    Iso.trans_hom,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom]
  simp only [overMap,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [← Category.assoc (via u N).hom,← via_assoc g y j u N,
    Category.assoc (via y N).hom,Iso.inv_hom_id_assoc]

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
