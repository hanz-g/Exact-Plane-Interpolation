import EPIPaperIBridgeComparisonViaTensor

/-! The contact-fiber identity as an equality of ordinary maps in the ambient point -/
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

def atNode : (pb w).obj E ⟶ 𝟙_ B.Modules :=
  (via c E).hom ≫ (pb t).map z ≫ (pullbackObjUnitIso t).hom

def bundled : (pb s).obj (A ⊗ E) ⟶ (pb s).obj D :=
  (Functor.Monoidal.μIso (pb s) A E).inv ≫ a

theorem at_node (v : (pb s).obj (A ⊗ E) ≅ (pb s).obj D)
    (hv : v.hom = bundled a)
    (h : μ (pb t) _ _ ≫ (pb t).map a =
      evaluate (across c j n).hom ((pb t).map z ≫ (pullbackObjUnitIso t).hom)) :
    μ (pb w) A E ≫ (inFiber c v).hom = evaluate (inFiber j n).hom (atNode c z) := by
  have e : μ (pb s) A E ≫ v.hom = a := by
    rw [hv,bundled]
    exact (Functor.Monoidal.μIso (pb s) A E).hom_inv_id_assoc _
  rw [inFiber,Iso.trans_hom,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,← Category.assoc,
    via_tensor,Category.assoc,Category.assoc,← Category.assoc ((pb t).map (μ (pb s) A E)),
    ← Functor.map_comp,e,← Category.assoc (μ (pb t) _ _),h,move_evaluation,atNode]
  simp only [across,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc,
    Iso.hom_inv_id,Category.comp_id]

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
