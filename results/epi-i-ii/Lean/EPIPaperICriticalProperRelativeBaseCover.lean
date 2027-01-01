import EPIPaperICriticalProperRelativeTwoOpenOverlap
import Mathlib.AlgebraicGeometry.RelativeGluing

/-! The actual X₀ and marked-center complement of the common projective
DVR plane as a locally directed WalkingSpan. Only original graph kernels. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalProperRelativeBaseCover

open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeTwoOpenOverlap

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev properBaseLeft (k : Type u) [Field k] :
    AffinePlane (Base k) ⟶ OriginalProperPlane k :=
  xZeroParameterization (Base k)

abbrev properBaseRight (p : Marks k) :
    (originalProjectiveComplement p).toScheme ⟶ OriginalProperPlane k :=
  Scheme.Opens.ι (X := OriginalProperPlane k) (originalProjectiveComplement p)

abbrev properBaseOverlap (p : Marks k) : (AffinePlane (Base k)).Opens :=
  properBaseLeft k ⁻¹ᵁ originalProjectiveComplement p

abbrev baseOverlapLeft (p : Marks k) :
    (properBaseOverlap p).toScheme ⟶ AffinePlane (Base k) :=
  Scheme.Opens.ι (properBaseOverlap p)

abbrev baseOverlapRight (p : Marks k) :
    (properBaseOverlap p).toScheme ⟶ (originalProjectiveComplement p).toScheme :=
  morphismRestrict (properBaseLeft k) (originalProjectiveComplement p)

theorem properBaseLeft_openImmersion (k : Type u) [Field k] :
    IsOpenImmersion (properBaseLeft k) :=
  xZeroParameterization_isOpenImmersion (Base k)

attribute [local instance] properBaseLeft_openImmersion

theorem baseOverlap_isPullback (p : Marks k) :
    IsPullback (baseOverlapRight p) (baseOverlapLeft p) (properBaseRight p)
      (properBaseLeft k) :=
  isPullback_morphismRestrict (properBaseLeft k) (originalProjectiveComplement p)

theorem baseOverlapRight_openImmersion (p : Marks k) :
    IsOpenImmersion (baseOverlapRight p) :=
  MorphismProperty.of_isPullback (baseOverlap_isPullback p).flip
    (properBaseLeft_openImmersion k)

attribute [local instance] baseOverlapRight_openImmersion

theorem originalProperBaseArms_cover (p : Marks k) :
    (properBaseLeft k).opensRange ⊔ (properBaseRight p).opensRange = ⊤ := by
  have hLeft : (properBaseLeft k).opensRange = XZeroOpen (Base k) := by
    let U := XZeroOpen (Base k)
    let e := projectiveXZeroAffineIso (Base k)
    have h : e.hom ≫ U.ι = properBaseLeft k :=
      projectiveXZeroAffineIso_hom_over_actual_plane (Base k)
    apply TopologicalSpace.Opens.ext
    change Set.range (properBaseLeft k) = (U : Set (OriginalProperPlane k))
    exact (congrArg (fun f : AffinePlane (Base k) ⟶ OriginalProperPlane k => Set.range f) h.symm).trans
      (congrArg (fun V : (OriginalProperPlane k).Opens => (V : Set (OriginalProperPlane k)))
        ((Scheme.Hom.opensRange_comp_of_isIso e.hom U.ι).trans (Scheme.Opens.opensRange_ι U)))
  have hRight : (properBaseRight p).opensRange = originalProjectiveComplement p :=
    Scheme.Opens.opensRange_ι _
  rw [hLeft, hRight]
  exact original_projective_two_opens_cover p

abbrev properBaseSpan (p : Marks k) : WalkingSpan ⥤ Scheme.{u} :=
  span (baseOverlapLeft p) (baseOverlapRight p)

def properBaseArrow (p : Marks k) :
    ∀ i : WalkingSpan, (properBaseSpan p).obj i ⟶ OriginalProperPlane k := by
  rintro (_ | _ | _)
  · exact baseOverlapLeft p ≫ properBaseLeft k
  · exact properBaseLeft k
  · exact (properBaseRight p)

theorem properBaseArrow_openImmersion (p : Marks k)
    (i : WalkingSpan) : IsOpenImmersion (properBaseArrow p i) := by
  rcases i with (_ | _ | _)
  · change IsOpenImmersion (baseOverlapLeft p ≫ properBaseLeft k)
    infer_instance
  · change IsOpenImmersion (properBaseLeft k)
    infer_instance
  · change IsOpenImmersion (properBaseRight p)
    infer_instance

theorem properBaseSpan_over_plane (p : Marks k)
    {i j : WalkingSpan} (k : i ⟶ j) :
    (properBaseSpan p).map k ≫ properBaseArrow p j = properBaseArrow p i := by
  change WalkingSpan.Hom i j at k
  cases k with
  | id i =>
    change (properBaseSpan p).map (𝟙 i) ≫ properBaseArrow p i = properBaseArrow p i
    have hMap := (properBaseSpan p).map_id i
    exact (congrArg (fun f : (properBaseSpan p).obj i ⟶ (properBaseSpan p).obj i =>
      f ≫ properBaseArrow p i) hMap).trans (Category.id_comp (properBaseArrow p i))
  | init n =>
    cases n
    · rfl
    · change baseOverlapRight p ≫ (properBaseRight p) = baseOverlapLeft p ≫ properBaseLeft k
      exact (baseOverlap_isPullback p).w

/-- The two actual base arms cover and the third object is their actual overlap. -/
def properSpanOpenCover (p : Marks k) : (OriginalProperPlane k).OpenCover.{0} :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) WalkingSpan (properBaseSpan p).obj
    (properBaseArrow p) (by
      intro z
      have hz : z ∈ (properBaseLeft k).opensRange ⊔ (properBaseRight p).opensRange :=
        (originalProperBaseArms_cover p).ge
          (show z ∈ (⊤ : (OriginalProperPlane k).Opens) from trivial)
      rcases hz with hz | hz
      · obtain ⟨x, hx⟩ := Scheme.Hom.mem_opensRange.mp hz
        exact ⟨WalkingSpan.left, x, hx⟩
      · obtain ⟨x, hx⟩ := Scheme.Hom.mem_opensRange.mp hz
        exact ⟨WalkingSpan.right, x, hx⟩)
    (properBaseArrow_openImmersion p)

instance properSpanOpenCover_category (p : Marks k) :
    Category (properSpanOpenCover p).I₀ :=
  inferInstanceAs (Category WalkingSpan)

instance properSpanOpenCover_small (p : Marks k) :
    Small.{u} (properSpanOpenCover p).I₀ :=
  inferInstanceAs (Small.{u} WalkingSpan)

instance properSpanOpenCover_thin (p : Marks k) :
    Quiver.IsThin (properSpanOpenCover p).I₀ :=
  inferInstanceAs (Quiver.IsThin WalkingSpan)

private theorem span_lift_points (p : Marks k) :
    ∀ {i j : WalkingSpan} (x : (properBaseSpan p).obj i)
      (y : (properBaseSpan p).obj j), properBaseArrow p i x = properBaseArrow p j y →
      ∃ (k : WalkingSpan) (ki : k ⟶ i) (kj : k ⟶ j) (z : (properBaseSpan p).obj k),
        (properBaseSpan p).map ki z = x ∧ (properBaseSpan p).map kj z = y := by
  have viaArrow {i j : WalkingSpan} (d : i ⟶ j) (x : (properBaseSpan p).obj i)
      (y : (properBaseSpan p).obj j) (h : properBaseArrow p i x = properBaseArrow p j y) :
      ∃ (k : WalkingSpan) (ki : k ⟶ i) (kj : k ⟶ j) (z : (properBaseSpan p).obj k),
        (properBaseSpan p).map ki z = x ∧ (properBaseSpan p).map kj z = y := by
    let _ : IsOpenImmersion (properBaseArrow p j) := properBaseArrow_openImmersion p j
    refine ⟨i, 𝟙 i, d, x, ?_, (properBaseArrow p j).injective ?_⟩
    · simp
    · have h' := congrArg (fun f : (properBaseSpan p).obj i ⟶ OriginalProperPlane k => f x)
        (properBaseSpan_over_plane p d)
      exact (Scheme.Hom.comp_apply ((properBaseSpan p).map d) (properBaseArrow p j) x).symm.trans
        (h'.trans h)
  have viaReverse {i j : WalkingSpan} (d : j ⟶ i) (x : (properBaseSpan p).obj i)
      (y : (properBaseSpan p).obj j) (h : properBaseArrow p i x = properBaseArrow p j y) :
      ∃ (k : WalkingSpan) (ki : k ⟶ i) (kj : k ⟶ j) (z : (properBaseSpan p).obj k),
        (properBaseSpan p).map ki z = x ∧ (properBaseSpan p).map kj z = y := by
    obtain ⟨k, kj, ki, z, hzj, hzi⟩ := viaArrow d y x h.symm
    exact ⟨k, ki, kj, z, hzi, hzj⟩
  rintro (_ | _ | _) (_ | _ | _) x y hxy
  · exact viaArrow (𝟙 WalkingSpan.zero) x y hxy
  · exact viaArrow WalkingSpan.Hom.fst x y hxy
  · exact viaArrow WalkingSpan.Hom.snd x y hxy
  · exact viaReverse WalkingSpan.Hom.fst x y hxy
  · exact viaArrow (𝟙 WalkingSpan.left) x y hxy
  · change (properBaseLeft k) x = (properBaseRight p) y at hxy
    obtain ⟨z, hl, hr⟩ := Scheme.exists_preimage_of_isPullback (baseOverlap_isPullback p).flip x y hxy
    exact ⟨WalkingSpan.zero, WalkingSpan.Hom.fst, WalkingSpan.Hom.snd, z, hl, hr⟩
  · exact viaReverse WalkingSpan.Hom.snd x y hxy
  · change (properBaseRight p) x = (properBaseLeft k) y at hxy
    obtain ⟨z, hr, hl⟩ := Scheme.exists_preimage_of_isPullback (baseOverlap_isPullback p) x y hxy
    exact ⟨WalkingSpan.zero, WalkingSpan.Hom.snd, WalkingSpan.Hom.fst, z, hr, hl⟩
  · exact viaArrow (𝟙 WalkingSpan.right) x y hxy

instance properSpanOpenCover_locallyDirected (p : Marks k) :
    (properSpanOpenCover p).LocallyDirected where
  trans k := (properBaseSpan p).map k
  trans_id i := (properBaseSpan p).map_id i
  trans_comp s t := (properBaseSpan p).map_comp s t
  w k := properBaseSpan_over_plane p k
  directed := by
    intro i j x
    let f := properBaseArrow p i
    let g := properBaseArrow p j
    let fstπ := pullback.fst f g
    let q := pullback.snd f g
    have he : f (fstπ x) = g (q x) :=
      (Scheme.Hom.comp_apply fstπ f x).symm.trans
        ((congrArg (fun m : pullback f g ⟶ OriginalProperPlane k => m x) pullback.condition).trans
          (Scheme.Hom.comp_apply q g x))
    obtain ⟨k, ki, kj, z, hz, _⟩ := span_lift_points p (fstπ x) (q x) he
    let l := (properBaseSpan p).map ki
    let r := (properBaseSpan p).map kj
    have hcomm : l ≫ f = r ≫ g :=
      (properBaseSpan_over_plane p ki).trans (properBaseSpan_over_plane p kj).symm
    let d := pullback.lift l r hcomm
    refine ⟨k, ki, kj, z, ?_⟩
    change d z = x
    let _ : IsOpenImmersion g := properBaseArrow_openImmersion p j
    apply (pullback.fst f g).injective
    have hd : d ≫ fstπ = l := pullback.lift_fst l r hcomm
    exact (Scheme.Hom.comp_apply d fstπ z).symm.trans
      ((congrArg (fun m : (properBaseSpan p).obj k ⟶ (properBaseSpan p).obj i => m z) hd).trans hz)
  property_trans := by
    intro i j k
    change WalkingSpan.Hom i j at k
    cases k with
    | id i =>
      let t : WalkingSpan := i
      change IsOpenImmersion ((properBaseSpan p).map (𝟙 t))
      have hMap := (properBaseSpan p).map_id t
      exact Eq.mpr (congrArg
        (fun f : (properBaseSpan p).obj t ⟶ (properBaseSpan p).obj t => IsOpenImmersion f) hMap)
        (inferInstanceAs (IsOpenImmersion (𝟙 ((properBaseSpan p).obj t))))
    | init n =>
      cases n
      · change IsOpenImmersion (baseOverlapLeft p)
        infer_instance
      · change IsOpenImmersion (baseOverlapRight p)
        infer_instance


end
end EPIPaperI.CriticalProperRelativeBaseCover
