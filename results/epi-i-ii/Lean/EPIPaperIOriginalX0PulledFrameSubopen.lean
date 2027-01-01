import EPIPaperIOriginalX0SemanticPulledGenerator

/-! The actual pulled X₀ frame trivializes sections on every genuine
subopen of π⁻¹D₊X₀; this statement does not use a model of π. -/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0PulledFrameSubopen

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalX0PulledFrameIso (actualPulledX₀FrameIso)
open EPIPaperI.OriginalX0SemanticPulledGenerator (chartO actualPulledFrame_semantic_self_one)

universe u
noncomputable section
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : Scheme.{u}} (π : Y ⟶ originalPlane K)

/-- The actual adjunct of the true local coefficient isomorphism. -/
abbrev chartCoordinate (D : ℕ) :
    pulledTwist π D ⟶ (pushforward (chartPreimage π).ι).obj (chartO π) :=
  (restrictAdjunction (chartPreimage π).ι).unit.app (pulledTwist π D) ≫
    (pushforward (chartPreimage π).ι).map (actualPulledX₀FrameIso π D).hom

private theorem coordinate_frame_one (D : ℕ) (U : Y.Opens) (hU : U ≤ chartPreimage π) :
    (chartCoordinate π D).app U
      ((pulledTwist π D).presheaf.map (homOfLE hU).op (pulledX₀Frame π D)) =
    (1 : Γ((chartPreimage π).toScheme, (chartPreimage π).ι ⁻¹ᵁ U)) := by
  let W := chartPreimage π
  let j := W.ι
  let C := chartCoordinate π D
  let k : U ⟶ W := homOfLE hU
  let r := ((Opens.map j.base).map k).op
  have hW : C.app W (pulledX₀Frame π D) = (1 : Γ(W.toScheme, j ⁻¹ᵁ W)) :=
    actualPulledFrame_semantic_self_one π D
  have hn :
      C.app U ((pulledTwist π D).presheaf.map k.op (pulledX₀Frame π D)) =
        (W.toScheme.presheaf.map r).hom (C.app W (pulledX₀Frame π D)) :=
    C.mapPresheaf.naturality_apply k.op (pulledX₀Frame π D)
  exact hn.trans ((congrArg (W.toScheme.presheaf.map r).hom hW).trans
    (map_one (W.toScheme.presheaf.map r).hom))

/-- Reading a multiple of the same semantic frame gives the section-ring
map of the actual open inclusion, not an identification of abstract rings. -/
theorem actual_pulledFrame_coordinate_smul
    (D : ℕ) (U : Y.Opens) (hU : U ≤ chartPreimage π) (a : Γ(Y, U)) :
    (chartCoordinate π D).app U
      (a • (pulledTwist π D).presheaf.map (homOfLE hU).op (pulledX₀Frame π D)) =
    ((chartPreimage π).ι.app U).hom a := by
  let W := chartPreimage π
  let j := W.ι
  let C := chartCoordinate π D
  let w := (pulledTwist π D).presheaf.map (homOfLE hU).op (pulledX₀Frame π D)
  have h := C.app_smul a w
  change C.app U (a • w) =
    (j.app U).hom a * (show Γ(W.toScheme, j ⁻¹ᵁ U) from C.app U w) at h
  exact h.trans ((congrArg (fun t : Γ(W.toScheme, j ⁻¹ᵁ U) => (j.app U).hom a * t)
    (coordinate_frame_one π D U hU)).trans (mul_one ((j.app U).hom a)))

private theorem chartCoordinate_app_isIso
    (D : ℕ) (U : Y.Opens) (hU : U ≤ chartPreimage π) :
    IsIso ((chartCoordinate π D).app U) := by
  let W := chartPreimage π
  let j := W.ι
  let M := pulledTwist π D
  let η := ((restrictAdjunction j).unit.app M).app U
  have hRange : U ≤ j.opensRange := hU.trans (Scheme.Opens.opensRange_ι W).ge
  have hImage : j ''ᵁ (j ⁻¹ᵁ U) = U :=
    (j.image_preimage_eq_opensRange_inf U).trans (inf_eq_right.mpr hRange)
  have hPath : homOfLE (j.image_preimage_le U) = eqToHom hImage := Subsingleton.elim _ _
  have hη : IsIso η := by
    change IsIso (((restrictAdjunction j).unit.app M).app U)
    rw [restrictAdjunction_unit_app_app, hPath, eqToHom_op]
    exact Functor.map_isIso _ _
  let e := actualPulledX₀FrameIso π D
  have he : IsIso e.hom := CategoryTheory.Iso.isIso_hom e
  have hApp : IsIso (e.hom.app (j ⁻¹ᵁ U)) :=
    (Scheme.Modules.Hom.isIso_iff_isIso_app.mp he) (j ⁻¹ᵁ U)
  change IsIso (η ≫ e.hom.app (j ⁻¹ᵁ U))
  exact CategoryTheory.IsIso.comp_isIso' hη hApp

/-- The same original frame makes the scalar-to-section map bijective
on any actual subopen, including nonaffine and empty subopens. -/
theorem actual_pulledFrame_smul_bijective
    (D : ℕ) (U : Y.Opens) (hU : U ≤ chartPreimage π) :
    Function.Bijective
      (fun a : Γ(Y, U) =>
        a • (pulledTwist π D).presheaf.map (homOfLE hU).op (pulledX₀Frame π D)) := by
  let W := chartPreimage π
  let j := W.ι
  let C := chartCoordinate π D
  let w := (pulledTwist π D).presheaf.map (homOfLE hU).op (pulledX₀Frame π D)
  let _ : IsIso (C.app U) := chartCoordinate_app_isIso π D U hU
  let _ : IsIso (j.app U) := j.isIso_app U (hU.trans (Scheme.Opens.opensRange_ι W).ge)
  have hC : Function.Injective (C.app U) := (ConcreteCategory.bijective_of_isIso (C.app U)).1
  have hj : Function.Bijective (j.app U).hom := ConcreteCategory.bijective_of_isIso (j.app U)
  have hRead (a : Γ(Y, U)) : C.app U (a • w) = (j.app U).hom a :=
    actual_pulledFrame_coordinate_smul π D U hU a
  change Function.Bijective (fun a : Γ(Y, U) => a • w)
  constructor
  · intro a b h
    apply hj.1
    exact (hRead a).symm.trans
      ((congrArg (fun t : Γ(pulledTwist π D, U) => C.app U t) h).trans (hRead b))
  · intro t
    obtain ⟨a, ha⟩ := hj.2 (C.app U t)
    exact ⟨a, hC ((hRead a).trans ha)⟩

end
end EPIPaperI.OriginalX0PulledFrameSubopen
