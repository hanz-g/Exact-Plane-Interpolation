import BiranIIOriginalFirstTagTwoColimitIso

/-! Isomorphism of the literal originalFirstGluedRees objects, retaining
both original affine rosters, their center ideals and every chart arrow.
The base is the literal original parameter product of a variable surface.
The two previously checked tag-colimit descents are instantiated with the
original relative diagrams, off-support cartesian charts and actual open
images. No replacement blowup or new chart choice is made. -/
namespace BiranII.OriginalFirstGluedReesIsoOfChartTransport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart BiranII.OriginalFirstCenterRelativeBase
open BiranII.OriginalFirstCenterRelativeSourceDiagram BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstTagTwoColimitIso
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
private theorem original_off_image_inverse
    {X Y : Scheme.{u}} (e : X ≅ Y) (W : X.Opens) (W' : Y.Opens)
    (hW : e.hom ''ᵁ W = W') : e.inv ''ᵁ W' = W := by
  calc
    _ = e.inv ''ᵁ (e.hom ''ᵁ W) := congrArg (fun V : Y.Opens => e.inv ''ᵁ V) hW.symm
    _ = _ := by
      rw [← Scheme.Hom.comp_image]
      apply TopologicalSpace.Opens.ext
      change Set.image (e.hom ≫ e.inv) (W : Set ↥X) = (W : Set ↥X)
      calc
        _ = Set.image (𝟙 X) (W : Set ↥X) :=
          congrArg (fun f : X ⟶ X => Set.image f (W : Set ↥X)) e.hom_inv_id
        _ = _ := by
          change Set.image id (W : Set ↥X) = (W : Set ↥X)
          exact Set.image_id _

private theorem original_off_image_factor
    {X Y : Scheme.{u}} (e : X ≅ Y) (W : X.Opens) (W' : Y.Opens)
    (hW : e.hom ''ᵁ W = W') (R : {V : X.Opens // V ≤ W}) :
    ∃ t : R.val.toScheme ⟶ W'.toScheme, t ≫ W'.ι = R.val.ι ≫ e.hom := by
  let hR : e.hom ''ᵁ R.val ≤ W' := (e.hom.image_mono R.property).trans_eq hW
  refine ⟨(e.hom.isoImage R.val).hom ≫ Y.homOfLE hR,?_⟩
  rw [Category.assoc,Y.homOfLE_ι]
  exact e.hom.isoImage_hom_ι R.val

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (p0 p1 : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase0 : ∀ i, p0 i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (hbase1 : ∀ i, p1 i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (v0 v1 : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y)
variable [∀ i, IsOpenImmersion (v0 i)] [∀ i, IsOpenImmersion (v1 i)]
variable (hv0 : ∀ i, v0 i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (hv1 : ∀ i, v1 i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I0 I1 : (pullback π (originalParameterProjection k)).IdealSheafData)
variable (hI0 : I0 = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p0) (hbase := hbase0) i).ker)
variable (hI1 : I1 = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p1) (hbase := hbase1) i).ker)
variable (avoid0 : ∀ i l, l ≠ i → Disjoint (Set.range (v0 i)) (Set.range (p0 l)))
variable (avoid1 : ∀ i l, l ≠ i → Disjoint (Set.range (v1 i)) (Set.range (p1 l)))
variable (owns0 : ∀ i, Set.range (p0 i) ⊆ Set.range (v0 i))
variable (owns1 : ∀ i, Set.range (p1 i) ⊆ Set.range (v1 i))
local notation "Xb" => (pullback π (originalParameterProjection k))

local notation "Wb0" => (originalAbsoluteFirstCenterOffSupport (π := π) I0)
local notation "Tb0" => (ActualFirstGlueTag (π := π) (A := A) (v := v0) (hv := hv0) (I := I0))
local notation "Pc0" => (originalFirstReesPiece (π := π) (A := A) (v := v0) (hv := hv0) (I := I0))
local notation "Pb0" => (originalFirstReesComponent (π := π) (A := A) (v := v0) (hv := hv0) (I := I0))
local notation "Zb0" => (originalFirstGluedRees (π := π) (A := A) (v := v0) (hv := hv0) (I := I0)
  (p := p0) (hbase := hbase0) (hI := hI0) (avoid := avoid0) (owns := owns0))
local notation "Qb0" => (originalFirstGluedToProduct (π := π) (A := A) (v := v0) (hv := hv0) (I := I0)
  (p := p0) (hbase := hbase0) (hI := hI0) (avoid := avoid0) (owns := owns0))
local notation "Lb0" a:arg => (originalFirstGluedChart (π := π) (A := A) (v := v0) (hv := hv0) (I := I0)
  (p := p0) (hbase := hbase0) (hI := hI0) (avoid := avoid0) (owns := owns0) a)

local notation "Wb1" => (originalAbsoluteFirstCenterOffSupport (π := π) I1)
local notation "Tb1" => (ActualFirstGlueTag (π := π) (A := A) (v := v1) (hv := hv1) (I := I1))
local notation "Pc1" => (originalFirstReesPiece (π := π) (A := A) (v := v1) (hv := hv1) (I := I1))
local notation "Pb1" => (originalFirstReesComponent (π := π) (A := A) (v := v1) (hv := hv1) (I := I1))
local notation "Zb1" => (originalFirstGluedRees (π := π) (A := A) (v := v1) (hv := hv1) (I := I1)
  (p := p1) (hbase := hbase1) (hI := hI1) (avoid := avoid1) (owns := owns1))
local notation "Qb1" => (originalFirstGluedToProduct (π := π) (A := A) (v := v1) (hv := hv1) (I := I1)
  (p := p1) (hbase := hbase1) (hI := hI1) (avoid := avoid1) (owns := owns1))
local notation "Lb1" a:arg => (originalFirstGluedChart (π := π) (A := A) (v := v1) (hv := hv1) (I := I1)
  (p := p1) (hbase := hbase1) (hI := hI1) (avoid := avoid1) (owns := owns1) a)
theorem actual_original_first_glued_rees_iso_of_chart_transport
    (e : Xb ≅ Xb) (σ : Tb0 ≃ Tb1)
    (z : ∀ a : Tb0, Pc0 a ≅ Pc1 (σ a))
    (hz : ∀ a : Tb0, (z a).hom ≫ (Pb1 (σ a) ≫ (σ a).baseOpen.ι) =
      (Pb0 a ≫ a.baseOpen.ι) ≫ e.hom)
    (hW : e.hom ''ᵁ Wb0 = Wb1) :
    let Z0 : Scheme.{u} := Zb0
    let Z1 : Scheme.{u} := Zb1
    let Q0 : Z0 ⟶ Xb := Qb0
    let Q1 : Z1 ⟶ Xb := Qb1
    let L0 : ∀ a : Tb0, Pc0 a ⟶ Z0 := fun a => Lb0 a
    let L1 : ∀ a : Tb1, Pc1 a ⟶ Z1 := fun a => Lb1 a
    ∃ E : Z0 ≅ Z1,
      (∀ a : Tb0, L0 a ≫ E.hom = (z a).hom ≫ L1 (σ a)) ∧
      (∀ a : Tb0, L1 (σ a) ≫ E.inv = (z a).inv ≫ L0 a) ∧
      E.hom ≫ Q1 = Q0 ≫ e.hom ∧ E.inv ≫ Q0 = Q1 ≫ e.inv := by
  intro Z0 Z1 Q0 Q1 L0 L1
  let _ : (originalFirstGlueCover (π := π) (A := A) (v := v0) (hv := hv0) (I := I0)
      (p := p0) (hbase := hbase0) (hI := hI0) (owns := owns0)).LocallyDirected :=
    originalFirstGlueCoverDirected (π := π) (A := A) (v := v0) (hv := hv0) (I := I0)
      (p := p0) (hbase := hbase0) (hI := hI0) (avoid := avoid0) (owns := owns0)
  let _ : (originalFirstGlueCover (π := π) (A := A) (v := v1) (hv := hv1) (I := I1)
      (p := p1) (hbase := hbase1) (hI := hI1) (owns := owns1)).LocallyDirected :=
    originalFirstGlueCoverDirected (π := π) (A := A) (v := v1) (hv := hv1) (I := I1)
      (p := p1) (hbase := hbase1) (hI := hI1) (avoid := avoid1) (owns := owns1)
  let d0 := originalFirstRelativeGluingData (π := π) (A := A) (v := v0) (hv := hv0) (I := I0)
      (p := p0) (hbase := hbase0) (hI := hI0) (avoid := avoid0) (owns := owns0)
  let d1 := originalFirstRelativeGluingData (π := π) (A := A) (v := v1) (hv := hv1) (I := I1)
      (p := p1) (hbase := hbase1) (hI := hI1) (avoid := avoid1) (owns := owns1)
  let F : Tb0 ⥤ Scheme.{u} := d0.functor
  let G : Tb1 ⥤ Scheme.{u} := d1.functor
  let _ : HasColimit F := inferInstanceAs (HasColimit d0.functor)
  let _ : HasColimit G := inferInstanceAs (HasColimit d1.functor)
  let q0 : colimit F ⟶ Xb := d0.toBase
  let q1 : colimit G ⟶ Xb := d1.toBase
  have hOn0 (a : Tb0) : colimit.ι F a ≫ q0 = Pb0 a ≫ a.baseOpen.ι :=
    d0.ι_toBase a
  have hOn1 (a : Tb1) : colimit.ι G a ≫ q1 = Pb1 a ≫ a.baseOpen.ι :=
    d1.ι_toBase a
  have hBase (a : Tb0) :
      (z a).hom ≫ (colimit.ι G (σ a) ≫ q1) = (colimit.ι F a ≫ q0) ≫ e.hom := by
    calc
      _ = (z a).hom ≫ (Pb1 (σ a) ≫ (σ a).baseOpen.ι) :=
        congrArg (fun m => (z a).hom ≫ m) (hOn1 (σ a))
      _ = (Pb0 a ≫ a.baseOpen.ι) ≫ e.hom := hz a
      _ = _ := congrArg (fun m => m ≫ e.hom) (hOn0 a).symm
  let b0 : Tb0 := FirstCenterTag.off Wb0 le_rfl
  let b1 : Tb1 := FirstCenterTag.off Wb1 le_rfl
  have hCart0 : IsPullback (𝟙 (Wb0).toScheme) (colimit.ι F b0) (Wb0).ι q0 :=
    d0.isPullback_natTrans_ι_toBase b0
  have hCart1 : IsPullback (𝟙 (Wb1).toScheme) (colimit.ι G b1) (Wb1).ι q1 :=
    d1.isPullback_natTrans_ι_toBase b1
  have hFact0 (R : {V : (Xb).Opens // V ≤ Wb0}) :
      ∃ t : F.obj ⟨Sum.inr R⟩ ⟶ (Wb1).toScheme,
        t ≫ (Wb1).ι = colimit.ι F ⟨Sum.inr R⟩ ≫ (q0 ≫ e.hom) := by
    obtain ⟨t,ht⟩ := original_off_image_factor e Wb0 Wb1 hW R
    have hM : colimit.ι F ⟨Sum.inr R⟩ ≫ q0 = R.val.ι :=
      (hOn0 ⟨Sum.inr R⟩).trans (Category.id_comp R.val.ι)
    exact ⟨t,ht.trans ((congrArg (fun m => m ≫ e.hom) hM.symm).trans (Category.assoc _ _ _))⟩
  have hFact1 (R : {V : (Xb).Opens // V ≤ Wb1}) :
      ∃ t : G.obj ⟨Sum.inr R⟩ ⟶ (Wb0).toScheme,
        t ≫ (Wb0).ι = colimit.ι G ⟨Sum.inr R⟩ ≫ (q1 ≫ e.inv) := by
    obtain ⟨t,ht⟩ := original_off_image_factor e.symm Wb1 Wb0
      (original_off_image_inverse e Wb0 Wb1 hW) R
    have hM : colimit.ι G ⟨Sum.inr R⟩ ≫ q1 = R.val.ι :=
      (hOn1 ⟨Sum.inr R⟩).trans (Category.id_comp R.val.ι)
    exact ⟨t,ht.trans ((congrArg (fun m => m ≫ e.inv) hM.symm).trans (Category.assoc _ _ _))⟩
  let a0 : F.obj b0 ⟶ (Wb0).toScheme := 𝟙 (Wb0).toScheme
  let a1 : G.obj b1 ⟶ (Wb1).toScheme := 𝟙 (Wb1).toScheme
  let _ : IsIso a0 := CategoryTheory.IsIso.id (Wb0).toScheme
  let _ : IsIso a1 := CategoryTheory.IsIso.id (Wb1).toScheme
  exact actual_original_first_two_tag_colimit_iso_of_off_cartesian
    F G q0 q1 e σ z hBase a0 a1 hCart0 hCart1 hFact0 hFact1

end
end BiranII.OriginalFirstGluedReesIsoOfChartTransport
