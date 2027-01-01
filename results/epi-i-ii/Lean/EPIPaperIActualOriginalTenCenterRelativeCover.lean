import EPIPaperIActualOriginalTenCenterTwoOpenBase
import Mathlib.AlgebraicGeometry.RelativeGluing

/-! The genuine original X₀/complement cover as a locally directed
WalkingSpan, using the true overlap pullback. No blowup is introduced here. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRelativeCover

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalX₀CoverParameterization_openImmersion

abbrev originalBaseSpan (I : (originalPlane K).IdealSheafData) : WalkingSpan ⥤ Scheme.{u} :=
  span (baseOverlapLeft I) (baseOverlapRight I)

def originalBaseArrow (I : (originalPlane K).IdealSheafData) :
    ∀ i : WalkingSpan, (originalBaseSpan I).obj i ⟶ originalPlane K := by
  rintro (_ | _ | _)
  · exact baseOverlapLeft I ≫ parameterization K
  · exact parameterization K
  · exact (Scheme.Opens.ι (X := originalPlane K) (centerComplement I))

theorem originalBaseArrow_openImmersion (I : (originalPlane K).IdealSheafData)
    (i : WalkingSpan) : IsOpenImmersion (originalBaseArrow I i) := by
  rcases i with (_ | _ | _)
  · change IsOpenImmersion (baseOverlapLeft I ≫ parameterization K)
    infer_instance
  · change IsOpenImmersion (parameterization K)
    infer_instance
  · change IsOpenImmersion (Scheme.Opens.ι (X := originalPlane K) (centerComplement I))
    infer_instance

theorem originalBaseSpan_over_plane (I : (originalPlane K).IdealSheafData)
    {i j : WalkingSpan} (k : i ⟶ j) :
    (originalBaseSpan I).map k ≫ originalBaseArrow I j = originalBaseArrow I i := by
  change WalkingSpan.Hom i j at k
  cases k with
  | id i =>
    change (originalBaseSpan I).map (𝟙 i) ≫ originalBaseArrow I i = originalBaseArrow I i
    have hMap := (originalBaseSpan I).map_id i
    exact (congrArg (fun f : (originalBaseSpan I).obj i ⟶ (originalBaseSpan I).obj i =>
      f ≫ originalBaseArrow I i) hMap).trans (Category.id_comp (originalBaseArrow I i))
  | init n =>
    cases n
    · rfl
    · change baseOverlapRight I ≫ (Scheme.Opens.ι (X := originalPlane K) (centerComplement I)) = baseOverlapLeft I ≫ parameterization K
      exact (baseOverlap_isPullback I).w

/-- The two actual base arms cover and the third object is their actual overlap. -/
def originalSpanOpenCover (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) : (originalPlane K).OpenCover.{0} :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) WalkingSpan (originalBaseSpan I).obj
    (originalBaseArrow I) (by
      intro z
      have hz : z ∈ (parameterization K).opensRange ⊔ (Scheme.Opens.ι (X := originalPlane K) (centerComplement I)).opensRange :=
        (originalTwoBaseArms_cover a b I hI).ge
          (show z ∈ (⊤ : (originalPlane K).Opens) from trivial)
      rcases hz with hz | hz
      · obtain ⟨x, hx⟩ := Scheme.Hom.mem_opensRange.mp hz
        exact ⟨WalkingSpan.left, x, hx⟩
      · obtain ⟨x, hx⟩ := Scheme.Hom.mem_opensRange.mp hz
        exact ⟨WalkingSpan.right, x, hx⟩)
    (originalBaseArrow_openImmersion I)

instance originalSpanOpenCover_category (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    Category (originalSpanOpenCover a b I hI).I₀ :=
  inferInstanceAs (Category WalkingSpan)

instance originalSpanOpenCover_small (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    Small.{u} (originalSpanOpenCover a b I hI).I₀ :=
  inferInstanceAs (Small.{u} WalkingSpan)

instance originalSpanOpenCover_thin (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    Quiver.IsThin (originalSpanOpenCover a b I hI).I₀ :=
  inferInstanceAs (Quiver.IsThin WalkingSpan)

private theorem span_lift_points (I : (originalPlane K).IdealSheafData) :
    ∀ {i j : WalkingSpan} (x : (originalBaseSpan I).obj i)
      (y : (originalBaseSpan I).obj j), originalBaseArrow I i x = originalBaseArrow I j y →
      ∃ (k : WalkingSpan) (ki : k ⟶ i) (kj : k ⟶ j) (z : (originalBaseSpan I).obj k),
        (originalBaseSpan I).map ki z = x ∧ (originalBaseSpan I).map kj z = y := by
  have viaArrow {i j : WalkingSpan} (d : i ⟶ j) (x : (originalBaseSpan I).obj i)
      (y : (originalBaseSpan I).obj j) (h : originalBaseArrow I i x = originalBaseArrow I j y) :
      ∃ (k : WalkingSpan) (ki : k ⟶ i) (kj : k ⟶ j) (z : (originalBaseSpan I).obj k),
        (originalBaseSpan I).map ki z = x ∧ (originalBaseSpan I).map kj z = y := by
    let _ : IsOpenImmersion (originalBaseArrow I j) := originalBaseArrow_openImmersion I j
    refine ⟨i, 𝟙 i, d, x, ?_, (originalBaseArrow I j).injective ?_⟩
    · simp
    · have h' := congrArg (fun f : (originalBaseSpan I).obj i ⟶ originalPlane K => f x)
        (originalBaseSpan_over_plane I d)
      exact (Scheme.Hom.comp_apply ((originalBaseSpan I).map d) (originalBaseArrow I j) x).symm.trans
        (h'.trans h)
  have viaReverse {i j : WalkingSpan} (d : j ⟶ i) (x : (originalBaseSpan I).obj i)
      (y : (originalBaseSpan I).obj j) (h : originalBaseArrow I i x = originalBaseArrow I j y) :
      ∃ (k : WalkingSpan) (ki : k ⟶ i) (kj : k ⟶ j) (z : (originalBaseSpan I).obj k),
        (originalBaseSpan I).map ki z = x ∧ (originalBaseSpan I).map kj z = y := by
    obtain ⟨k, kj, ki, z, hzj, hzi⟩ := viaArrow d y x h.symm
    exact ⟨k, ki, kj, z, hzi, hzj⟩
  rintro (_ | _ | _) (_ | _ | _) x y hxy
  · exact viaArrow (𝟙 WalkingSpan.zero) x y hxy
  · exact viaArrow WalkingSpan.Hom.fst x y hxy
  · exact viaArrow WalkingSpan.Hom.snd x y hxy
  · exact viaReverse WalkingSpan.Hom.fst x y hxy
  · exact viaArrow (𝟙 WalkingSpan.left) x y hxy
  · change (parameterization K) x = (Scheme.Opens.ι (X := originalPlane K) (centerComplement I)) y at hxy
    obtain ⟨z, hl, hr⟩ := Scheme.exists_preimage_of_isPullback (baseOverlap_isPullback I).flip x y hxy
    exact ⟨WalkingSpan.zero, WalkingSpan.Hom.fst, WalkingSpan.Hom.snd, z, hl, hr⟩
  · exact viaReverse WalkingSpan.Hom.snd x y hxy
  · change (Scheme.Opens.ι (X := originalPlane K) (centerComplement I)) x = (parameterization K) y at hxy
    obtain ⟨z, hr, hl⟩ := Scheme.exists_preimage_of_isPullback (baseOverlap_isPullback I) x y hxy
    exact ⟨WalkingSpan.zero, WalkingSpan.Hom.snd, WalkingSpan.Hom.fst, z, hr, hl⟩
  · exact viaArrow (𝟙 WalkingSpan.right) x y hxy

instance originalSpanOpenCover_locallyDirected (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    (originalSpanOpenCover a b I hI).LocallyDirected where
  trans k := (originalBaseSpan I).map k
  trans_id i := (originalBaseSpan I).map_id i
  trans_comp s t := (originalBaseSpan I).map_comp s t
  w k := originalBaseSpan_over_plane I k
  directed := by
    intro i j x
    let f := originalBaseArrow I i
    let g := originalBaseArrow I j
    let p := pullback.fst f g
    let q := pullback.snd f g
    have he : f (p x) = g (q x) :=
      (Scheme.Hom.comp_apply p f x).symm.trans
        ((congrArg (fun m : pullback f g ⟶ originalPlane K => m x) pullback.condition).trans
          (Scheme.Hom.comp_apply q g x))
    obtain ⟨k, ki, kj, z, hz, _⟩ := span_lift_points I (p x) (q x) he
    let l := (originalBaseSpan I).map ki
    let r := (originalBaseSpan I).map kj
    have hcomm : l ≫ f = r ≫ g :=
      (originalBaseSpan_over_plane I ki).trans (originalBaseSpan_over_plane I kj).symm
    let d := pullback.lift l r hcomm
    refine ⟨k, ki, kj, z, ?_⟩
    change d z = x
    let _ : IsOpenImmersion g := originalBaseArrow_openImmersion I j
    apply (pullback.fst f g).injective
    have hd : d ≫ p = l := pullback.lift_fst l r hcomm
    exact (Scheme.Hom.comp_apply d p z).symm.trans
      ((congrArg (fun m : (originalBaseSpan I).obj k ⟶ (originalBaseSpan I).obj i => m z) hd).trans hz)
  property_trans := by
    intro i j k
    change WalkingSpan.Hom i j at k
    cases k with
    | id i =>
      let t : WalkingSpan := i
      change IsOpenImmersion ((originalBaseSpan I).map (𝟙 t))
      have hMap := (originalBaseSpan I).map_id t
      exact Eq.mpr (congrArg
        (fun f : (originalBaseSpan I).obj t ⟶ (originalBaseSpan I).obj t => IsOpenImmersion f) hMap)
        (inferInstanceAs (IsOpenImmersion (𝟙 ((originalBaseSpan I).obj t))))
    | init n =>
      cases n
      · change IsOpenImmersion (baseOverlapLeft I)
        infer_instance
      · change IsOpenImmersion (baseOverlapRight I)
        infer_instance

end
end EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRelativeCover
