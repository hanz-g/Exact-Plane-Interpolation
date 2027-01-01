import EPIDirectionConormal
import EPIPaperICommonNormalParameterIdeal093

/-! Paper I, Section 2. Read the section of the ideal in the pulled back and untwisted extension. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.LineExtension
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ExtRow
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open scoped AlgebraicGeometry
universe u
variable {X Z : Scheme.{u}}

section
/-! Tensor and pullback coherence for the ideal section. -/
variable {M N P : X.Modules}
open Functor.LaxMonoidal

/-- Pull back a map from the unit using the monoidal unit isomorphism. -/
def pulledUnit (g : Z ⟶ X) (s : 𝟙_ X.Modules ⟶ N) :
    𝟙_ Z.Modules ⟶ (Scheme.Modules.pullback g).obj N :=
  ε (Scheme.Modules.pullback g) ≫ (Scheme.Modules.pullback g).map s

theorem right_unit_map (F : X.Modules ⥤ Z.Modules) [F.Monoidal]
    (M : X.Modules) (s : 𝟙_ X.Modules ⟶ N) :
    F.map ((ρ_ M).inv ≫ M ◁ s) ≫ (Functor.Monoidal.μIso F M N).inv =
      (ρ_ (F.obj M)).inv ≫ F.obj M ◁ (ε F ≫ F.map s) := by
  rw [F.map_comp,Functor.Monoidal.map_rightUnitor_inv]
  simp only [Category.assoc,whiskerLeft_comp,← μ_natural_right_assoc,
    Functor.Monoidal.μIso_inv,Functor.Monoidal.μ_δ,Category.comp_id]

theorem swap_unit (s : 𝟙_ X.Modules ⟶ N) (a : M ⟶ P) :
    (ρ_ M).inv ≫ M ◁ s ≫ (β_ M N).hom ≫ N ◁ a =
      a ≫ (λ_ P).inv ≫ s ▷ P := by
  have h : (ρ_ M).inv ≫ (β_ M (𝟙_ X.Modules)).hom = (λ_ M).inv := by
    apply (cancel_mono (λ_ M).hom).mp
    rw [Category.assoc,braiding_leftUnitor,Iso.inv_hom_id,Iso.inv_hom_id]
  rw [BraidedCategory.braiding_naturality_right_assoc,← Category.assoc,h,← whisker_exchange,
    leftUnitor_inv_naturality_assoc]
end

section
/-! Track the unit while untwisting the pullback of the ideal to the marked curve. -/
variable (I : X.IdealSheafData) (g : Z ⟶ X)
  (L : InvertibleSheaf Z) (M : X.Modules)
  (e : (Scheme.Modules.pullback g).obj M ≅ L.obj.dual)

theorem tensor_section (s : Γ(I.sheaf,⊤)) :
    (Scheme.Modules.pullback g).map (M.tensorWithSection s) ≫
      (Scheme.Modules.pullback g).map (fromSite I M).inv ≫ (tensor_conormal I g L M e).hom =
    e.hom ≫ (unitor L).inv ≫ (twist L).map (pulledUnit g (I.sheaf.unitHomEquivTop.symm s)) := by
  let F := Scheme.Modules.pullback g
  let u : 𝟙_ X.Modules ⟶ I.sheaf := I.sheaf.unitHomEquivTop.symm s
  let b := e ≪≫ eqToIso (InvertibleSheaf.dual_obj L).symm
  change F.map ((ρ_ M).inv ≫ M ◁ u) ≫
      F.map (fromSite I M).inv ≫ F.map (fromSite I M).hom ≫
        (Functor.Monoidal.μIso F M I.sheaf).inv ≫
          (β_ (F.obj M) (F.obj I.sheaf)).hom ≫
            (𝟙 (F.obj I.sheaf) ⊗ₘ b.hom) = _
  rw [← Category.assoc (F.map (fromSite I M).inv),← F.map_comp,Iso.inv_hom_id,
    F.map_id,Category.id_comp,id_tensorHom,← Category.assoc]
  erw [right_unit_map F M u,Category.assoc,swap_unit]
  change (e.hom ≫ (eqToIso (InvertibleSheaf.dual_obj L).symm).hom) ≫ _ =
    e.hom ≫ ((eqToIso (InvertibleSheaf.dual_obj L)).inv ≫ (λ_ L.dual.obj).inv) ≫ _
  erw [Category.assoc,Category.assoc (eqToIso _).inv]
  rfl
end

section
/-! Identify the first arrow through the actual first-order ideal, before classifying the row. -/
variable {A U : X.Modules} {ε : Γ(X,⊤)} (g : Z ⟶ X)
  (D : ExtRow A A) (b : U ⟶ A) (L : InvertibleSheaf Z)
  (r : (Scheme.Modules.pullback g).obj A ≅ L.obj.dual)
  (e : (D.along b).E ≅ siteTensor D.E g.ker.sheaf)
  (hD : globalSectionsSmul D.E ε = D.p ≫ D.i) (hg : g.appTop ε = 0)
  (hE : HasNativeCofinalFrames D.E)
  (he : e.hom ≫ nativeIdealLineMultiplication g.ker D.E = Limits.pullback.fst D.p b)
include hE he

/-- Read the first arrow after passing from the fibre product to the
ambient ideal and then cancelling the invertible twist. -/
theorem read_parameter (s : Γ(g.ker.sheaf,⊤)) (hs : g.ker.sheafι.app ⊤ s = ε) :
    (Scheme.Modules.pullback g).map (D.along b).i ≫
        (ambient_conormal g.ker D b g L r e hD hg).hom =
      (r.hom ≫ (unitor L).inv) ≫ (twist L).map (pulledUnit g (g.ker.sheaf.unitHomEquivTop.symm s)) := by
  let F := Scheme.Modules.pullback g
  have hp : IsIso (F.map D.p) := iso_base D (scalar ε) hD F (scalar_zero ε g hg)
  let a := asIso (F.map D.p) ≪≫ r
  have y := parameter_lift g.ker D b s (hs.symm ▸ hD) hE e he
  apply (cancel_epi (F.map D.p)).mp
  change F.map D.p ≫ F.map (D.along b).i ≫ F.map e.hom ≫ (tensor_conormal g.ker g L D.E a).hom =
    F.map D.p ≫ (r.hom ≫ (unitor L).inv) ≫ _
  have z : D.p ≫ (D.along b).i ≫ e.hom =
      D.E.tensorWithSection s ≫ (fromSite g.ker D.E).inv := by
    rw [← y]
    simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rw [← Category.assoc (F.map (D.along b).i),← F.map_comp,← Category.assoc,← F.map_comp,z,
    F.map_comp,Category.assoc,tensor_section]
  change (F.map D.p ≫ r.hom) ≫ _ = _
  erw [Category.assoc,Category.assoc r.hom]
end

end
end EPI.Incidence.Coble.NormalPencil
