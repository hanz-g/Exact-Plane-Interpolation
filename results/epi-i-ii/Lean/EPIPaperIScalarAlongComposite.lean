import EPIPaperIScalarComponentsFromCuts

/-! Changing the ambient scheme preserves both readings -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u

open EPI.Incidence.Coble.Copies (SpecOf)
open Branch Lift
variable {K : Type u} [Field K]
    {X Y Z : Scheme.{u}} {M N F G : X.Modules} {U V : X.Opens}
    {q : Y ⟶ X} {p : SpecOf K ⟶ Y}
    {i : (pullback q).obj M ≅ (pullback q).obj N}
    {f : LineFrame M U} {g : LineFrame N U} {r : K}
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {D : TwoEnds K X Y Z} {a b a' b' : Bool → K}
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_tensorProduct)
variable {H J : LineBundleClass X}

variable {W : Scheme.{u}}

theorem iterated_section (k : W ⟶ Y) (t : Γ(M,U)) :
    ((pullbackComp k q).hom.app M).app _
        (k.pullbackSections _ _ (q.pullbackSections M U t)) =
      (k ≫ q).pullbackSections M U t := by
  rw [← q.pullbackSections_comp]
  change (((pullbackComp k q).inv.app M ≫ (pullbackComp k q).hom.app M).app _
    ((k ≫ q).pullbackSections M U t)) = _
  rw [(pullbackComp k q).inv_hom_id_app]
  rfl

def componentIso {k : W ⟶ Y}
    (j : (pullback (k ≫ q)).obj M ≅ (pullback (k ≫ q)).obj N) :
    (pullback k).obj ((pullback q).obj M) ≅ (pullback k).obj ((pullback q).obj N) :=
  (pullbackComp k q).app M ≪≫ j ≪≫ ((pullbackComp k q).app N).symm

theorem Along.ambient {k : W ⟶ Y} {w : SpecOf K ⟶ W}
    {j : (pullback (k ≫ q)).obj M ≅ (pullback (k ≫ q)).obj N}
    (h : Along (k ≫ q) w j f g r) :
    Along k w (componentIso j) (f.onPreimage q) (g.onPreimage q) r := by
  obtain ⟨u,c,d,z⟩ := h
  refine ⟨u,c,?_,z⟩
  have v := congrArg (fun x => ((pullbackComp k q).inv.app N).app ((k ≫ q) ⁻¹ᵁ U) x) d
  dsimp only at v
  rw [Scheme.Modules.Hom.app_smul,q.pullbackSections_comp] at v
  exact (congrArg (fun x => ((pullbackComp k q).inv.app N).app ((k ≫ q) ⁻¹ᵁ U)
    (j.hom.app ((k ≫ q) ⁻¹ᵁ U) x)) (iterated_section (q:=q) k f.section₀)).trans v

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
