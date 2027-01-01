import EPIPaperICriticalProperRelativeGlue
import EPIPaperICriticalActualRelativeReesMarkedCover

/-! Lift the verified full-DVR affine cut cover along the genuine left
Cartesian arm of the proper family. Its affine off-centre patch is
already in the genuine proper right arm, so no extra arm or chosen
abstract geometry is needed to cover the actual glued scheme. -/
namespace EPIPaperI.CriticalOriginalProperRelativeMarkedCutsAndRightCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeReesCutRange
open EPIPaperI.CriticalActualRelativeReesOffCenterArm
open EPIPaperI.CriticalActualRelativeReesMarkedCover
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeTwoOpenOverlap
open EPIPaperI.CriticalProperRelativeBaseCover
open EPIPaperI.CriticalProperRelativeGlue
open scoped AlgebraicGeometry

set_option autoImplicit false
universe u
variable {k : Type u} [Field k]

instance original_proper_relative_left_isOpenImmersion (p : Marks k)
    (hp : Function.Injective (centralMarks p)) :
    IsOpenImmersion (originalRelativeTwoOpenLeft p hp) :=
  MorphismProperty.of_isPullback (originalRelativeTwoOpen_left_cartesian p hp)
    (properBaseLeft_openImmersion k)

instance original_proper_relative_right_isOpenImmersion (p : Marks k)
    (hp : Function.Injective (centralMarks p)) :
    IsOpenImmersion (originalRelativeTwoOpenRight p hp) := by
  exact MorphismProperty.of_isPullback (originalRelativeTwoOpen_right_cartesian p hp)
    (show IsOpenImmersion (properBaseRight p) from inferInstance)

noncomputable abbrev originalProperRelativeMarkedCutMap (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) : Spec (CommRingCat.of (Cut p i a)) ⟶ originalRelativeTwoOpenGlued p hp :=
  cutInclusion p i a ≫ originalRelativeTwoOpenLeft p hp

theorem original_proper_relative_marked_cuts_or_right_cover (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (y : originalRelativeTwoOpenGlued p hp) :
    (∃ (i : Fin 10) (a : Fin 2) (z : Spec (CommRingCat.of (Cut p i a))),
      originalProperRelativeMarkedCutMap p hp i a z = y) ∨
    (∃ v : (originalProjectiveComplement p).toScheme,
      originalRelativeTwoOpenRight p hp v = y) := by
  let π := originalRelativeTwoOpenProjection p hp
  let U := XZeroOpen (Base k)
  let V := originalProjectiveComplement p
  by_cases hy : π y ∈ V
  · let v : V.toScheme := ⟨π y, hy⟩
    obtain ⟨z, _, hz⟩ := Scheme.exists_preimage_of_isPullback
      (originalRelativeTwoOpen_right_cartesian p hp) v y rfl
    exact Or.inr ⟨z, hz⟩
  · have hc : π y ∈ U ⊔ V := (original_projective_two_opens_cover p).ge (Set.mem_univ _)
    have hu : π y ∈ U := (TopologicalSpace.Opens.mem_sup.mp hc).resolve_right hy
    let y₀ : U.toScheme := ⟨π y, hu⟩
    let e := projectiveXZeroAffineIso (Base k)
    let x₀ := e.inv y₀
    have h₁ : e.hom x₀ = y₀ :=
      congrArg (fun f : U.toScheme ⟶ U.toScheme => f y₀) e.inv_hom_id
    have h₂ : (properBaseLeft k).base x₀ = π.base y := by
      calc
        properBaseLeft k x₀ = (e.hom ≫ U.ι) x₀ :=
          congrArg (fun f : AffinePlane (Base k) ⟶ OriginalProperPlane k => f x₀)
            (projectiveXZeroAffineIso_hom_over_actual_plane (Base k)).symm
        _ = π y := congrArg (fun z : U.toScheme => U.ι z) h₁
    obtain ⟨s, _, hs⟩ := Scheme.exists_preimage_of_isPullback
      (originalRelativeTwoOpen_left_cartesian p hp) x₀ y h₂
    have hs' : s ∈ ⨆ b, originalRelativeMarkedCover p b :=
      (original_relative_marked_cover p hp).ge (Set.mem_univ _)
    obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp hs'
    rcases b with ⟨i,a⟩ | w
    · obtain ⟨z,hz⟩ := Scheme.Hom.mem_opensRange.mp
        (show s ∈ (cutInclusion p i a).opensRange from hb)
      exact Or.inl ⟨i, a, z, (congrArg (originalRelativeTwoOpenLeft p hp) hz).trans hs⟩
    · have hv : projection p s ∈ (properBaseLeft k) ⁻¹ᵁ V := by
        rw [original_projective_complement_on_actual_X0 p hp]
        exact hb
      change properBaseLeft k (projection p s) ∈ V at hv
      have h := congrArg (fun f : ActualRelativeRees p ⟶ OriginalProperPlane k => f s)
        (originalRelativeTwoOpen_left_over_plane p hp)
      change π (originalRelativeTwoOpenLeft p hp s) = properBaseLeft k (projection p s) at h
      rw [hs] at h
      exact (hy (h.symm ▸ hv)).elim

theorem original_proper_relative_marked_opens_and_right_sup_eq_top (p : Marks k)
    (hp : Function.Injective (centralMarks p)) :
    (⨆ j : Fin 10 × Fin 2, (originalProperRelativeMarkedCutMap p hp j.1 j.2).opensRange) ⊔
      (originalRelativeTwoOpenRight p hp).opensRange = ⊤ := by
  apply le_antisymm le_top
  intro y _
  apply TopologicalSpace.Opens.mem_sup.mpr
  rcases original_proper_relative_marked_cuts_or_right_cover p hp y with ⟨i,a,z,hz⟩ | ⟨v,hv⟩
  · exact Or.inl (TopologicalSpace.Opens.mem_iSup.mpr ⟨(i,a), Scheme.Hom.mem_opensRange.mpr ⟨z,hz⟩⟩)
  · exact Or.inr (Scheme.Hom.mem_opensRange.mpr ⟨v,hv⟩)

end EPIPaperI.CriticalOriginalProperRelativeMarkedCutsAndRightCover
