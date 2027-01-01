import EPIPaperISexticOriginalCobleDVRNativeFirstOverlap
import Mathlib.AlgebraicGeometry.RelativeGluing

/-! The actual relative X₀/complement span cover of the same original
projective Coble DVR plane. No new base or covering assumption. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane)
noncomputable section
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleDVRPlaneParameterization_isOpenImmersion

private theorem nativeDVRBaseCover_exact :
    ((originalCobleDVRPlaneParameterization K)).opensRange ⊔ ((Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVRProjectiveCenter K v).support.compl)).opensRange = ⊤ := by
  have h : ((originalCobleDVRPlaneParameterization K)).opensRange = originalCobleDVRPlane_X₀Open K := by
    apply TopologicalSpace.Opens.ext
    exact originalCobleDVRPlaneParameterization_range K
  exact (congrArg₂ (fun (U₁ U₂ : ((originalCobleDVRPlane K)).Opens) => U₁ ⊔ U₂) h
      (Scheme.Opens.opensRange_ι (X := originalCobleDVRPlane K)
        (originalCobleDVRProjectiveCenter K v).support.compl)).trans
    (originalCobleDVRProjectiveCenter_baseCover K v)

abbrev originalCobleDVRNativeBaseSpan : WalkingSpan ⥤ Scheme.{u} :=
  span (((originalCobleDVRNativeBaseOverlap K v).ι)) ((morphismRestrict (originalCobleDVRPlaneParameterization K) (originalCobleDVRProjectiveCenter K v).support.compl))

def originalCobleDVRNativeBaseArrow :
    ∀ i : WalkingSpan, (originalCobleDVRNativeBaseSpan K v).obj i ⟶ (originalCobleDVRPlane K) := by
  rintro (_ | _ | _)
  · exact ((originalCobleDVRNativeBaseOverlap K v).ι) ≫ (originalCobleDVRPlaneParameterization K)
  · exact (originalCobleDVRPlaneParameterization K)
  · exact ((Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVRProjectiveCenter K v).support.compl))

theorem originalCobleDVRNativeBaseArrow_openImmersion
    (i : WalkingSpan) : IsOpenImmersion (originalCobleDVRNativeBaseArrow K v i) := by
  rcases i with (_ | _ | _)
  · change IsOpenImmersion (((originalCobleDVRNativeBaseOverlap K v).ι) ≫ (originalCobleDVRPlaneParameterization K))
    infer_instance
  · change IsOpenImmersion ((originalCobleDVRPlaneParameterization K))
    infer_instance
  · change IsOpenImmersion ((Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVRProjectiveCenter K v).support.compl))
    infer_instance

theorem originalCobleDVRNativeBaseSpan_over_plane
    {i j : WalkingSpan} (k : i ⟶ j) :
    (originalCobleDVRNativeBaseSpan K v).map k ≫ originalCobleDVRNativeBaseArrow K v j = originalCobleDVRNativeBaseArrow K v i := by
  change WalkingSpan.Hom i j at k
  cases k with
  | id i =>
    change (originalCobleDVRNativeBaseSpan K v).map (𝟙 i) ≫ originalCobleDVRNativeBaseArrow K v i = originalCobleDVRNativeBaseArrow K v i
    have hMap := (originalCobleDVRNativeBaseSpan K v).map_id i
    exact (congrArg (fun f : (originalCobleDVRNativeBaseSpan K v).obj i ⟶ (originalCobleDVRNativeBaseSpan K v).obj i =>
      f ≫ originalCobleDVRNativeBaseArrow K v i) hMap).trans (Category.id_comp (originalCobleDVRNativeBaseArrow K v i))
  | init n =>
    cases n
    · rfl
    · change (morphismRestrict (originalCobleDVRPlaneParameterization K) (originalCobleDVRProjectiveCenter K v).support.compl) ≫ ((Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVRProjectiveCenter K v).support.compl)) = ((originalCobleDVRNativeBaseOverlap K v).ι) ≫ (originalCobleDVRPlaneParameterization K)
      exact ((isPullback_morphismRestrict (originalCobleDVRPlaneParameterization K) (originalCobleDVRProjectiveCenter K v).support.compl)).w

/-- The two actual base arms cover and the third object is their actual overlap. -/
def originalCobleDVRNativeBaseSpanCover : ((originalCobleDVRPlane K)).OpenCover.{0} :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) WalkingSpan (originalCobleDVRNativeBaseSpan K v).obj
    (originalCobleDVRNativeBaseArrow K v) (by
      intro z
      have hz : z ∈ ((originalCobleDVRPlaneParameterization K)).opensRange ⊔ ((Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVRProjectiveCenter K v).support.compl)).opensRange :=
        (nativeDVRBaseCover_exact K v).ge
          (show z ∈ (⊤ : ((originalCobleDVRPlane K)).Opens) from trivial)
      rcases hz with hz | hz
      · obtain ⟨x, hx⟩ := Scheme.Hom.mem_opensRange.mp hz
        exact ⟨WalkingSpan.left, x, hx⟩
      · obtain ⟨x, hx⟩ := Scheme.Hom.mem_opensRange.mp hz
        exact ⟨WalkingSpan.right, x, hx⟩)
    (originalCobleDVRNativeBaseArrow_openImmersion K v)

instance originalCobleDVRNativeBaseSpanCover_category :
    Category (originalCobleDVRNativeBaseSpanCover K v).I₀ :=
  inferInstanceAs (Category WalkingSpan)

instance originalCobleDVRNativeBaseSpanCover_small :
    Small.{u} (originalCobleDVRNativeBaseSpanCover K v).I₀ :=
  inferInstanceAs (Small.{u} WalkingSpan)

instance originalCobleDVRNativeBaseSpanCover_thin :
    Quiver.IsThin (originalCobleDVRNativeBaseSpanCover K v).I₀ :=
  inferInstanceAs (Quiver.IsThin WalkingSpan)

private theorem span_lift_points :
    ∀ {i j : WalkingSpan} (x : (originalCobleDVRNativeBaseSpan K v).obj i)
      (y : (originalCobleDVRNativeBaseSpan K v).obj j), originalCobleDVRNativeBaseArrow K v i x = originalCobleDVRNativeBaseArrow K v j y →
      ∃ (k : WalkingSpan) (ki : k ⟶ i) (kj : k ⟶ j) (z : (originalCobleDVRNativeBaseSpan K v).obj k),
        (originalCobleDVRNativeBaseSpan K v).map ki z = x ∧ (originalCobleDVRNativeBaseSpan K v).map kj z = y := by
  have viaArrow {i j : WalkingSpan} (d : i ⟶ j) (x : (originalCobleDVRNativeBaseSpan K v).obj i)
      (y : (originalCobleDVRNativeBaseSpan K v).obj j) (h : originalCobleDVRNativeBaseArrow K v i x = originalCobleDVRNativeBaseArrow K v j y) :
      ∃ (k : WalkingSpan) (ki : k ⟶ i) (kj : k ⟶ j) (z : (originalCobleDVRNativeBaseSpan K v).obj k),
        (originalCobleDVRNativeBaseSpan K v).map ki z = x ∧ (originalCobleDVRNativeBaseSpan K v).map kj z = y := by
    let _ : IsOpenImmersion (originalCobleDVRNativeBaseArrow K v j) := originalCobleDVRNativeBaseArrow_openImmersion K v j
    refine ⟨i, 𝟙 i, d, x, ?_, (originalCobleDVRNativeBaseArrow K v j).injective ?_⟩
    · simp
    · have h' := congrArg (fun f : (originalCobleDVRNativeBaseSpan K v).obj i ⟶ (originalCobleDVRPlane K) => f x)
        (originalCobleDVRNativeBaseSpan_over_plane K v d)
      exact (Scheme.Hom.comp_apply ((originalCobleDVRNativeBaseSpan K v).map d) (originalCobleDVRNativeBaseArrow K v j) x).symm.trans
        (h'.trans h)
  have viaReverse {i j : WalkingSpan} (d : j ⟶ i) (x : (originalCobleDVRNativeBaseSpan K v).obj i)
      (y : (originalCobleDVRNativeBaseSpan K v).obj j) (h : originalCobleDVRNativeBaseArrow K v i x = originalCobleDVRNativeBaseArrow K v j y) :
      ∃ (k : WalkingSpan) (ki : k ⟶ i) (kj : k ⟶ j) (z : (originalCobleDVRNativeBaseSpan K v).obj k),
        (originalCobleDVRNativeBaseSpan K v).map ki z = x ∧ (originalCobleDVRNativeBaseSpan K v).map kj z = y := by
    obtain ⟨k, kj, ki, z, hzj, hzi⟩ := viaArrow d y x h.symm
    exact ⟨k, ki, kj, z, hzi, hzj⟩
  rintro (_ | _ | _) (_ | _ | _) x y hxy
  · exact viaArrow (𝟙 WalkingSpan.zero) x y hxy
  · exact viaArrow WalkingSpan.Hom.fst x y hxy
  · exact viaArrow WalkingSpan.Hom.snd x y hxy
  · exact viaReverse WalkingSpan.Hom.fst x y hxy
  · exact viaArrow (𝟙 WalkingSpan.left) x y hxy
  · change ((originalCobleDVRPlaneParameterization K)) x = ((Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVRProjectiveCenter K v).support.compl)) y at hxy
    obtain ⟨z, hl, hr⟩ := Scheme.exists_preimage_of_isPullback ((isPullback_morphismRestrict (originalCobleDVRPlaneParameterization K) (originalCobleDVRProjectiveCenter K v).support.compl)).flip x y hxy
    exact ⟨WalkingSpan.zero, WalkingSpan.Hom.fst, WalkingSpan.Hom.snd, z, hl, hr⟩
  · exact viaReverse WalkingSpan.Hom.snd x y hxy
  · change ((Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVRProjectiveCenter K v).support.compl)) x = ((originalCobleDVRPlaneParameterization K)) y at hxy
    obtain ⟨z, hr, hl⟩ := Scheme.exists_preimage_of_isPullback ((isPullback_morphismRestrict (originalCobleDVRPlaneParameterization K) (originalCobleDVRProjectiveCenter K v).support.compl)) x y hxy
    exact ⟨WalkingSpan.zero, WalkingSpan.Hom.snd, WalkingSpan.Hom.fst, z, hr, hl⟩
  · exact viaArrow (𝟙 WalkingSpan.right) x y hxy

instance originalCobleDVRNativeBaseSpanCover_locallyDirected :
    (originalCobleDVRNativeBaseSpanCover K v).LocallyDirected where
  trans k := (originalCobleDVRNativeBaseSpan K v).map k
  trans_id i := (originalCobleDVRNativeBaseSpan K v).map_id i
  trans_comp s t := (originalCobleDVRNativeBaseSpan K v).map_comp s t
  w k := originalCobleDVRNativeBaseSpan_over_plane K v k
  directed := by
    intro i j x
    let f := originalCobleDVRNativeBaseArrow K v i
    let g := originalCobleDVRNativeBaseArrow K v j
    let p := pullback.fst f g
    let q := pullback.snd f g
    have he : f (p x) = g (q x) :=
      (Scheme.Hom.comp_apply p f x).symm.trans
        ((congrArg (fun m : pullback f g ⟶ (originalCobleDVRPlane K) => m x) pullback.condition).trans
          (Scheme.Hom.comp_apply q g x))
    obtain ⟨k, ki, kj, z, hz, _⟩ := span_lift_points K v (p x) (q x) he
    let leftMap := (originalCobleDVRNativeBaseSpan K v).map ki
    let rightMap := (originalCobleDVRNativeBaseSpan K v).map kj
    have hcomm : leftMap ≫ f = rightMap ≫ g :=
      (originalCobleDVRNativeBaseSpan_over_plane K v ki).trans (originalCobleDVRNativeBaseSpan_over_plane K v kj).symm
    let d := pullback.lift leftMap rightMap hcomm
    refine ⟨k, ki, kj, z, ?_⟩
    change d z = x
    let _ : IsOpenImmersion g := originalCobleDVRNativeBaseArrow_openImmersion K v j
    apply (pullback.fst f g).injective
    have hd : d ≫ p = leftMap := pullback.lift_fst leftMap rightMap hcomm
    exact (Scheme.Hom.comp_apply d p z).symm.trans
      ((congrArg (fun m : (originalCobleDVRNativeBaseSpan K v).obj k ⟶ (originalCobleDVRNativeBaseSpan K v).obj i => m z) hd).trans hz)
  property_trans := by
    intro i j k
    change WalkingSpan.Hom i j at k
    cases k with
    | id i =>
      let t : WalkingSpan := i
      change IsOpenImmersion ((originalCobleDVRNativeBaseSpan K v).map (𝟙 t))
      have hMap := (originalCobleDVRNativeBaseSpan K v).map_id t
      exact Eq.mpr (congrArg
        (fun f : (originalCobleDVRNativeBaseSpan K v).obj t ⟶ (originalCobleDVRNativeBaseSpan K v).obj t => IsOpenImmersion f) hMap)
        (inferInstanceAs (IsOpenImmersion (𝟙 ((originalCobleDVRNativeBaseSpan K v).obj t))))
    | init n =>
      cases n
      · change IsOpenImmersion (((originalCobleDVRNativeBaseOverlap K v).ι))
        infer_instance
      · change IsOpenImmersion ((morphismRestrict (originalCobleDVRPlaneParameterization K) (originalCobleDVRProjectiveCenter K v).support.compl))
        infer_instance

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
