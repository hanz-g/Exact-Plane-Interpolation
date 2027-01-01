import BiranIINativeClosedLineFramedRestriction

/-! Surjectivity of the literal finite seam difference on a common
affine native line frame. This supplies the local epimorphism in
the manuscript's closed support short exact sequence; it does not
assert surjectivity of the global section difference. -/
namespace BiranII.NativeAffineSeamDifferenceSurjective
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineFramedRestriction
open BiranII.ClosedSubschemeAffineSectionEqualizer
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
theorem actual_native_affine_seam_difference_surjective
    {X : Scheme.{u}} {ι : Type w} (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (M : X.Modules) (U : X.affineOpens) (s : Γ(M,U.val))
    (hFrame : ∀ K : X.IdealSheafData,
      Function.Bijective (actualClosedLineFramedValue K M U s)) :
    let C (i : ι) := (actualClosedLineRestriction (show I ≤ I ⊔ J i from le_sup_left) M).app U.val
    let E (i : ι) := (actualClosedLineRestriction (show J i ≤ I ⊔ J i from le_sup_right) M).app U.val
    Function.Surjective
      (fun z : Γ(nativePushPullLine I.subschemeι M,U.val) ×
          (∀ i : ι, Γ(nativePushPullLine (J i).subschemeι M,U.val)) =>
        fun i => C i z.1 - E i (z.2 i)) := by
  classical
  intro C E
  have hE (i : ι) : Function.Surjective (E i) := by
    intro z
    obtain ⟨r,hr⟩ := (hFrame (I ⊔ J i)).2 z
    obtain ⟨a,ha⟩ := (I ⊔ J i).subschemeι_app_surjective U r
    let u : ClosedSections (J i) U := (J i).subschemeι.app U.val a
    let h : J i ≤ I ⊔ J i := le_sup_right
    have hu : closedNativeRestriction h U u = r :=
      (ConcreteCategory.congr_hom (actual_closed_structural_app_comp_restriction h U) a).trans ha
    refine ⟨actualClosedLineFramedValue (J i) M U s u,?_⟩
    exact (actual_closed_line_framed_value_restrict h M U s u).trans
      ((congrArg (actualClosedLineFramedValue (I ⊔ J i) M U s) hu).trans hr)
  intro y
  choose z hz using fun i => hE i (-y i)
  refine ⟨(0,z),?_⟩
  funext i
  change C i 0 - E i (z i) = y i
  rw [map_zero,hz i,zero_sub,neg_neg]
end
end BiranII.NativeAffineSeamDifferenceSurjective
