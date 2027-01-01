import EPIPaperIBridgeComparisonAlongOldParameter

/-! The map common to the two legs agrees with the old identification in the actual marked fiber -/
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
open CategoryTheory.Limits MonoidalCategory
variable (c : w = t ≫ s) (j : w = d ≫ l)

def through : (pb b).obj M ⟶ (pb s).obj ((pb p).obj N) :=
  overMap r G ≫ (via e N).hom

def across {D E : Y.Modules} (m : (pb l).obj D ≅ (pb l).obj E) :
    (pb t).obj ((pb s).obj D) ≅ (pb t).obj ((pb s).obj E) :=
  (via c D).symm ≪≫ inFiber j m ≪≫ via c E

theorem leg_match (slope : leg g F = G ≫ (via g N).hom ≫ n.hom)
    (f : d = t ≫ i) :
    (pb t).map (leg e F) =
      (pb t).map (through e r G) ≫ (across c j n).hom := by
  have u : t ≫ b = w ≫ p := by rw [c,e,Category.assoc]
  have y : t ≫ b = d ≫ k := by rw [f,r,Category.assoc]
  let a : t ≫ b = t ≫ b := rfl
  have z := (cancel_epi (via a M).hom).mp (leg_on_old e F g r G n slope a c f j u y)
  rw [z,through,Functor.map_comp,Category.assoc,across,Iso.trans_hom,Iso.symm_hom,
    Iso.trans_hom,← Category.assoc ((pb t).map (via e N).hom),← Category.assoc (via a N).inv]
  have q := via_assoc e a c u N
  have v : (pb t).map (via e N).hom ≫ (via c ((pb p).obj N)).inv =
      (via a N).inv ≫ (via u N).hom := by
    apply (cancel_epi (via a N).hom).mp
    rw [← Category.assoc,q,Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]
  rw [v]

theorem through_epi [Epi G] : Epi (through e r G) := by
  unfold through overMap leg
  infer_instance

theorem through_zero {x : 𝟙_ X.Modules ⟶ M} (h : take k x ≫ G = 0) :
    take b x ≫ through e r G = 0 := by
  rw [through,overMap,← Category.assoc,← Category.assoc,take_leg,h,take_zero,zero_comp,zero_comp]

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
