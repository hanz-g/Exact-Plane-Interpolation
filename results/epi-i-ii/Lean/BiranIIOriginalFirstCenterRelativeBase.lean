import BiranIIOriginalFirstCenterRelativeIndex

namespace BiranII.OriginalFirstCenterRelativeBase
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterAffineRange BiranII.OriginalAbsoluteFirstCenterCover
open BiranII.OriginalFirstCenterRelativeIndex
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w}
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "Tb" => (ActualFirstGlueTag (π := π) (A := A) (v := v) (hv := hv) (I := I))

private theorem actual_first_tag_opens_cover [Finite ι]
    (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
    (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i)) :
    Wb ⊔ (⨆ i, Ub i) = ⊤ := by
  rcases isEmpty_or_nonempty ι with h₀ | hn
  · let _ : IsEmpty ι := h₀
    have hi : I = ⊤ := hI.trans (top_le_iff.mp (le_iInf fun i => isEmptyElim i))
    have hw : Wb = ⊤ := by
      apply top_le_iff.mp
      intro x _
      change x ∉ (I.support : Set ↥(Xb))
      rw [hi, Scheme.IdealSheafData.support_top]
      change x ∉ (∅ : Set ↥(Xb))
      simp
    rw [hw]
    exact top_le_iff.mp le_sup_left
  · let _ : Nonempty ι := hn
    exact actual_absolute_first_center_cover (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (owns := owns)

def originalFirstGlueCover [Finite ι]
    (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
    (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i)) : (Xb).OpenCover.{max u w} :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) Tb
    (fun a => a.baseOpen.toScheme) (fun a => a.baseOpen.ι)
    (by
      intro x
      have hx : x ∈ Wb ⊔ (⨆ i, Ub i) :=
        (actual_first_tag_opens_cover (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (owns := owns)).ge
          (show x ∈ (⊤ : (Xb).Opens) from trivial)
      rcases TopologicalSpace.Opens.mem_sup.mp hx with hx | hx
      · exact ⟨FirstCenterTag.off (U := Ub) (W := Wb) Wb le_rfl, ⟨x, hx⟩, rfl⟩
      · obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
        exact ⟨FirstCenterTag.marked (U := Ub) (W := Wb) i, ⟨x, hi⟩, rfl⟩)
    (fun _ => inferInstance)

variable [Finite ι]
variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
local notation "Cb" => (originalFirstGlueCover (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (owns := owns))

instance originalFirstGlueCover_category : Category (Cb).I₀ :=
  inferInstanceAs (Category Tb)

instance originalFirstGlueCover_small : Small.{u} (Cb).I₀ :=
  inferInstanceAs (Small.{u} Tb)

instance originalFirstGlueCover_thin : Quiver.IsThin (Cb).I₀ :=
  fun a b => @Preorder.subsingleton_hom Tb (inferInstance : Preorder Tb) (a : Tb) (b : Tb)

omit [Finite ι] in
def originalFirstGlueBaseTransition {a b : Tb} (f : a ⟶ b) :
    a.baseOpen.toScheme ⟶ b.baseOpen.toScheme :=
  (Xb).homOfLE (FirstCenterTag.baseOpen_mono f.le)

omit [Finite ι] in
theorem originalFirstGlueBaseTransition_over {a b : Tb} (f : a ⟶ b) :
    originalFirstGlueBaseTransition (π := π) (A := A) (v := v) (hv := hv) (I := I) f ≫ b.baseOpen.ι = a.baseOpen.ι :=
  (Xb).homOfLE_ι (FirstCenterTag.baseOpen_mono f.le)

theorem actual_original_first_glue_base_arrow (a : Tb) :
    (Cb).f a = a.baseOpen.ι := rfl

/-- The base category's actual pullback points are covered by its named
refinements. No new scheme object is chosen to replace an original open. -/
@[instance_reducible]
def originalFirstGlueCoverDirected
    (avoid : ∀ i j, j ≠ i → Disjoint (Set.range (v i)) (Set.range (p j))) :
    (Cb).LocallyDirected where
  trans f := originalFirstGlueBaseTransition (π := π) (A := A) (v := v) (hv := hv) (I := I) f
  trans_id i := (Xb).homOfLE_rfl i.baseOpen
  trans_comp {a b c} f g := by
    let f' : (a : Tb) ⟶ (b : Tb) := f
    let g' : (b : Tb) ⟶ (c : Tb) := g
    have ef : @LE.le Tb (inferInstance : LE Tb) (a : Tb) (b : Tb) := @CategoryTheory.leOfHom Tb
      (inferInstance : Preorder Tb) (a : Tb) (b : Tb) f'
    have eg : @LE.le Tb (inferInstance : LE Tb) (b : Tb) (c : Tb) := @CategoryTheory.leOfHom Tb
      (inferInstance : Preorder Tb) (b : Tb) (c : Tb) g'
    exact ((Xb).homOfLE_homOfLE (FirstCenterTag.baseOpen_mono ef)
      (FirstCenterTag.baseOpen_mono eg)).symm
  w f := originalFirstGlueBaseTransition_over (π := π) (A := A) (v := v) (hv := hv) (I := I) f
  property_trans {a b} f := by
    let e := originalFirstGlueBaseTransition (π := π) (A := A) (v := v) (hv := hv) (I := I) f
    have h : e ≫ b.baseOpen.ι = a.baseOpen.ι :=
      originalFirstGlueBaseTransition_over (π := π) (A := A) (v := v) (hv := hv) (I := I) f
    let _ : IsOpenImmersion (e ≫ b.baseOpen.ι) :=
      h.symm ▸ (inferInstance : IsOpenImmersion a.baseOpen.ι)
    exact IsOpenImmersion.of_comp e b.baseOpen.ι
  directed := by
    intro a b x
    let f := a.baseOpen.ι
    let g := b.baseOpen.ι
    let pf := pullback.fst f g
    let pg := pullback.snd f g
    have hxy : f (pf x) = g (pg x) :=
      (Scheme.Hom.comp_apply pf f x).symm.trans
        ((congrArg (fun a' : pullback f g ⟶ Xb => a' x) pullback.condition).trans
          (Scheme.Hom.comp_apply pg g x))
    obtain ⟨c, ha, hb, hc⟩ := actual_first_glue_tag_refines_intersection
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) a b
    let ca : c ⟶ a := CategoryTheory.homOfLE ha
    let cb : c ⟶ b := CategoryTheory.homOfLE hb
    have hx : f (pf x) ∈ a.baseOpen := (pf x).property
    have hy : f (pf x) ∈ b.baseOpen := hxy.symm ▸ (pg x).property
    have hz : f (pf x) ∈ c.baseOpen :=
      (congrArg (fun T : (Xb).Opens => f (pf x) ∈ T) hc).mpr
        (TopologicalSpace.Opens.mem_inf.mpr ⟨hx, hy⟩)
    let z : c.baseOpen.toScheme := ⟨f (pf x), hz⟩
    let l := originalFirstGlueBaseTransition (π := π) (A := A) (v := v) (hv := hv) (I := I) ca
    let r := originalFirstGlueBaseTransition (π := π) (A := A) (v := v) (hv := hv) (I := I) cb
    have he : l ≫ f = r ≫ g :=
      (originalFirstGlueBaseTransition_over (π := π) (A := A) (v := v) (hv := hv) (I := I) ca).trans
        (originalFirstGlueBaseTransition_over (π := π) (A := A) (v := v) (hv := hv) (I := I) cb).symm
    let d : c.baseOpen.toScheme ⟶ pullback f g := pullback.lift l r he
    refine ⟨c, ca, cb, z, ?_⟩
    change d z = x
    let _ : IsOpenImmersion pf := inferInstanceAs (IsOpenImmersion (pullback.fst f g))
    apply pf.injective
    have hf : d ≫ pf = l := pullback.lift_fst l r he
    have hl : l z = pf x := Subtype.ext ((Xb).homOfLE_apply (FirstCenterTag.baseOpen_mono ca.le) z)
    exact (Scheme.Hom.comp_apply d pf z).symm.trans
      ((congrArg (fun m : c.baseOpen.toScheme ⟶ a.baseOpen.toScheme => m z) hf).trans hl)

end
end BiranII.OriginalFirstCenterRelativeBase
