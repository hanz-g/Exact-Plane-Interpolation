import EPIPaperISexticOriginalCobleDVRNativeBaseSpanCover

/-! Reconstructed actual gluing of the original first Coble family:
the native Rees Proj of the original ten DVR graph ideals and the
identity over the complement of the actual projective center.
No abstract replacement scheme and no whole old fibre claim. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

abbrev originalCobleDVRNativeFirstSpan : WalkingSpan ⥤ Scheme.{u} :=
  span (((originalCobleDVRNativeReesOverlap K v).ι)) ((originalCobleDVRNativeOverlapRight K v))

private def nativeFirstNat :
    originalCobleDVRNativeFirstSpan K v ⟶ originalCobleDVRNativeBaseSpan K v :=
  spanHomMk ((originalCobleDVRNativeOverlapProjection K v)) ((originalCobleDVRNativeLeftProjection K v)) (𝟙 (Scheme.Opens.toScheme (X := (originalCobleDVRPlane K)) (originalCobleDVRProjectiveCenter K v).support.compl)) (originalCobleDVRNativeReesOverlap_left_isPullback K v).w.symm
    (Category.comp_id ((originalCobleDVRNativeOverlapRight K v)))

private theorem nativeFirstNat_equifibered : (nativeFirstNat K v).Equifibered := by
  intro i j t
  change WalkingSpan.Hom i j at t
  cases t with
  | id i =>
    let F := originalCobleDVRNativeFirstSpan K v
    let G := originalCobleDVRNativeBaseSpan K v
    let f : F.obj i ⟶ G.obj i := (nativeFirstNat K v).app i
    change IsPullback (F.map (𝟙 i)) f f (G.map (𝟙 i))
    have h : IsPullback (𝟙 (F.obj i)) f f (𝟙 (G.obj i)) := IsPullback.of_id_fst
    exact Eq.mpr (congrArg₂
      (fun (f₁ : F.obj i ⟶ F.obj i) (f₂ : G.obj i ⟶ G.obj i) => IsPullback f₁ f f f₂)
      (F.map_id i) (G.map_id i)) h
  | init n =>
    cases n
    · exact (originalCobleDVRNativeReesOverlap_left_isPullback K v).flip
    · exact (originalCobleDVRNativeReesOverlap_right_isPullback K v).flip

def originalCobleDVRNativeFirstData : ((originalCobleDVRNativeBaseSpanCover K v)).RelativeGluingData where
  functor := originalCobleDVRNativeFirstSpan K v
  natTrans := by
    change originalCobleDVRNativeFirstSpan K v ⟶ originalCobleDVRNativeBaseSpan K v
    exact nativeFirstNat K v
  equifibered := by
    change (nativeFirstNat K v).Equifibered
    exact nativeFirstNat_equifibered K v

/-- The first scheme uses the two given components and their canonical common overlap. -/
abbrev originalCobleDVRFirstGlued := (originalCobleDVRNativeFirstData K v).glued
abbrev originalCobleDVRFirstProjection : originalCobleDVRFirstGlued K v ⟶ (originalCobleDVRPlane K) :=
  (originalCobleDVRNativeFirstData K v).toBase
abbrev originalCobleDVRLeftProjection : (originalCobleDVRNativeLeftArm K v) ⟶ (Spec (CommRingCat.of (Plane K))) := (originalCobleDVRNativeLeftProjection K v)
abbrev originalCobleDVROffCenter : ((originalCobleDVRPlane K)).Opens := (originalCobleDVRProjectiveCenter K v).support.compl

abbrev originalCobleDVRFirstLeft : (originalCobleDVRNativeLeftArm K v) ⟶ originalCobleDVRFirstGlued K v := by
  let d := originalCobleDVRNativeFirstData K v
  exact colimit.ι d.functor WalkingSpan.left

abbrev originalCobleDVRFirstRight : (Scheme.Opens.toScheme (X := (originalCobleDVRPlane K)) (originalCobleDVRProjectiveCenter K v).support.compl) ⟶ originalCobleDVRFirstGlued K v := by
  let d := originalCobleDVRNativeFirstData K v
  exact colimit.ι d.functor WalkingSpan.right

theorem originalCobleDVRFirstLeft_cartesian :
    IsPullback (originalCobleDVRLeftProjection K v) (originalCobleDVRFirstLeft K v)
      (originalCobleDVRPlaneParameterization K) (originalCobleDVRFirstProjection K v) := by
  let d := originalCobleDVRNativeFirstData K v
  change IsPullback (d.natTrans.app WalkingSpan.left) (colimit.ι d.functor WalkingSpan.left)
    (((originalCobleDVRNativeBaseSpanCover K v)).f WalkingSpan.left) d.toBase
  exact d.isPullback_natTrans_ι_toBase WalkingSpan.left

theorem originalCobleDVRFirstRight_cartesian :
    IsPullback (𝟙 (Scheme.Opens.toScheme (X := (originalCobleDVRPlane K)) (originalCobleDVRProjectiveCenter K v).support.compl)) (originalCobleDVRFirstRight K v)
      (Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVRProjectiveCenter K v).support.compl) (originalCobleDVRFirstProjection K v) := by
  let d := originalCobleDVRNativeFirstData K v
  change IsPullback (d.natTrans.app WalkingSpan.right) (colimit.ι d.functor WalkingSpan.right)
    (((originalCobleDVRNativeBaseSpanCover K v)).f WalkingSpan.right) d.toBase
  exact d.isPullback_natTrans_ι_toBase WalkingSpan.right

/-- The actual original two-arm cover (false = native Rees left, true =
actual open identity right); the native overlap cover chart factors
through the Rees arm, so its index is unnecessary for coverage. -/
def originalCobleDVRFirstTwoArmCover : (originalCobleDVRFirstGlued K v).OpenCover.{0} := by
  let d := originalCobleDVRNativeFirstData K v
  let X : Bool → Scheme.{u} := fun k => Bool.rec (originalCobleDVRNativeLeftArm K v) (Scheme.Opens.toScheme (X := (originalCobleDVRPlane K)) (originalCobleDVRProjectiveCenter K v).support.compl) k
  let f : ∀ k, X k ⟶ originalCobleDVRFirstGlued K v := by
    intro k
    cases k
    · exact originalCobleDVRFirstLeft K v
    · exact originalCobleDVRFirstRight K v
  have hopen (k : Bool) : IsOpenImmersion (f k) := by
    cases k
    · exact MorphismProperty.of_isPullback (originalCobleDVRFirstLeft_cartesian K v)
        (originalCobleDVRPlaneParameterization_isOpenImmersion K)
    · exact MorphismProperty.of_isPullback (originalCobleDVRFirstRight_cartesian K v)
        (inferInstance : IsOpenImmersion (Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVRProjectiveCenter K v).support.compl))
  refine Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) Bool X f ?_ hopen
  intro x
  obtain ⟨i,z,hz⟩ := d.cover.exists_eq x
  change WalkingSpan at i
  rcases i with (_ | _ | _)
  · let b := d.functor.map WalkingSpan.Hom.fst
    have hz₀ : (colimit.ι d.functor WalkingSpan.zero) z = x := hz
    have hfac : b ≫ originalCobleDVRFirstLeft K v = colimit.ι d.functor WalkingSpan.zero :=
      colimit.w d.functor WalkingSpan.Hom.fst
    refine ⟨false,b z,?_⟩
    change (originalCobleDVRFirstLeft K v) (b z) = x
    exact (Scheme.Hom.comp_apply b (originalCobleDVRFirstLeft K v) z).symm.trans
      ((congrArg (fun g : d.functor.obj WalkingSpan.zero ⟶ originalCobleDVRFirstGlued K v => g z)
        hfac).trans hz₀)
  · exact ⟨false,z,hz⟩
  · exact ⟨true,z,hz⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
