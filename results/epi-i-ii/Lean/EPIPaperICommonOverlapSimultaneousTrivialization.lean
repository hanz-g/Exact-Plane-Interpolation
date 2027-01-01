import EPIPaperICommonOverlapScalarExtension
import EPIPaperICommonCoarseRegularAndFlat
import EPIPaperICommonSymmetricFrameIso

/-! I, §7.5. Obtain three actual frames on one neighbourhood from the ordinary invertible classes. -/

namespace EPI.FastChain.Overlap
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U O W V : X.Opens} {ι : Type}
variable {P : X.Modules}

section
/-! I, §7.5. A frame for a restriction gives an ambient frame on precisely its image. -/
variable {Y : Scheme.{u}} (p : Y ⟶ X) [IsOpenImmersion p] {A : Y.Opens}

theorem below_image (h : V ≤ p ''ᵁ A) :
    ∃ T : Y.Opens, T ≤ A ∧ p ''ᵁ T = V :=
  ⟨p ⁻¹ᵁ V,(p.preimage_mono h).trans (p.preimage_image_eq A).le,
    (p.image_preimage_eq_opensRange_inf _).trans
      (inf_eq_right.mpr (h.trans (p.image_le_opensRange A)))⟩

def imageFrame (m : LineFrame (M.restrict p) A) : LineFrame M (p ''ᵁ A) where
  section₀ := m.section₀
  frame V j := by
    obtain ⟨T,h,rfl⟩ := below_image p j.le
    have d := m.frame T (homOfLE h)
    have k := ConcreteCategory.bijective_of_isIso (p.appIso T).inv
    exact (k.of_comp_iff _).mp d
end

section
/-! I, §7.5. Trivialize three given line classes simultaneously near the mark. -/
open EPI.FastChain.Coarse TauCeti.AlgebraicGeometry
variable {C : LineBundleClass U.toScheme} {x : X}

theorem frame_along (a : EPI.FastChain.Coarse.Along U.ι M C) (h : x ∈ U) :
    ∃ W : X.Opens, x ∈ W ∧ W ≤ U ∧ Nonempty (LineFrame M W) := by
  obtain ⟨B,⟨e⟩,_⟩ := a
  let i := U.ι
  let y : U.toScheme := ⟨x,h⟩
  obtain ⟨J,hJ,⟨m⟩⟩ := line_around B y
  let k : B.obj ≅ M.restrict i := e.symm ≪≫ ((restrictFunctorIsoPullback i).app M).symm
  exact ⟨i ''ᵁ J,⟨y,hJ,rfl⟩,U.ι_image_le J,⟨imageFrame i (m.via k)⟩⟩

theorem three_frames {D E : LineBundleClass U.toScheme}
    (a : EPI.FastChain.Coarse.Along U.ι M C) (b : EPI.FastChain.Coarse.Along U.ι N D) (d : EPI.FastChain.Coarse.Along U.ι P E) (h : x ∈ U) :
    ∃ W : X.Opens, x ∈ W ∧ W ≤ U ∧ Nonempty (LineFrame M W) ∧
      Nonempty (LineFrame N W) ∧ Nonempty (LineFrame P W) := by
  obtain ⟨J,j,l,⟨m⟩⟩ := frame_along a h
  obtain ⟨K,k,_,⟨n⟩⟩ := frame_along b h
  obtain ⟨L,v,_,⟨p⟩⟩ := frame_along d h
  exact ⟨J ⊓ (K ⊓ L),⟨j,k,v⟩,inf_le_left.trans l,⟨m.restrict (homOfLE inf_le_left)⟩,
    ⟨n.restrict (homOfLE (inf_le_right.trans inf_le_left))⟩,
    ⟨p.restrict (homOfLE (inf_le_right.trans inf_le_right))⟩⟩
end

section
/-! I, §7.5. The auxiliary dual, quotient and scalar are simultaneously framed near an ordinary point. -/
open EPI.FastChain.Coarse TauCeti.AlgebraicGeometry
variable {C : LineBundleClass U.toScheme} {x : X}

theorem frames_for_extension [IsLocallyNoetherian X] [M.IsFinitePresentation]
    {D E : LineBundleClass U.toScheme}
    (a : EPI.FastChain.Coarse.Along U.ι M C)
    (b : EPI.FastChain.Coarse.Along U.ι N D)
    (d : EPI.FastChain.Coarse.Along U.ι P E) (h : x ∈ U) :
    ∃ W : X.Opens, x ∈ W ∧ W ≤ U ∧ Nonempty (LineFrame (dualOf M) W) ∧
      Nonempty (LineFrame (product M N) W) ∧ Nonempty (LineFrame P W) :=
  three_frames a.dual (a.prod b) d h
end

end
end EPI.FastChain.Overlap
