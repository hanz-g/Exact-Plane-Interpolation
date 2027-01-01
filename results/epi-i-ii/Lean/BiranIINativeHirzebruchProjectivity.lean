import BiranIINativeHirzebruchSmoothRuling
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample

/-! The genuine projective bundle is absolutely projective over the
same projective base. Its own O(1) is relatively ample by the actual
degree-one affine charts and the official relative--absolute theorem.
No embedding, ample line or alternate model is assumed. -/
namespace BiranII.NativeHirzebruchProjectivity
open AlgebraicGeometry CategoryTheory TopologicalSpace DirectSum
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles
open BiranII.NativeHirzebruchSmoothRuling
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_projective_bundle_relatively_ample
    {P : Scheme.{u}} (F : QuasicoherentSheaf P) [F.obj.IsFiniteType] :
    (LineBundleClass.mk (projectiveBundle.twistingSheaf P F.obj 1)).IsRelativelyAmple
      (projectiveBundle.projection P F.obj) := by
  let A := ((gradedSymmetricAlgebra P).obj F).obj
  let H : InvertibleSheaf A.relativeProj :=
    ⟨A.relativeProjTwistingSheaf 1,
      isInvertible_relativeProjTwistingSheaf_gradedSymmetricAlgebra F 1⟩
  let _ : IsProper A.relativeProjToBase :=
    isProper_relativeProjToBase_gradedSymmetricAlgebra F
  change (LineBundleClass.mk H).IsRelativelyAmple A.relativeProjToBase
  constructor
  intro U hU
  let G := A.gradedSectionsGrading U
  let j : Proj G ⟶ A.relativeProj := A.relativeProjCover.f ⟨U,hU⟩
  let _ : IsOpenImmersion j := A.isOpenImmersion_relativeProjCover_f ⟨U,hU⟩
  have hCov : (⨆ (b : G 1), Proj.basicOpen G (b : (⨁ n, Γ(A.X n,U)))) = ⊤ :=
    Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top G
      (CommMon.isGeneratedInDegreeOne_iff.mp
        (isGeneratedInDegreeOne_gradedSymmetricAlgebra F) U hU)
  let f : G 1 → (⨁ n, Γ(A.X n,U)) := Subtype.val
  have hf (b : G 1) : f b ∈ G 1 := b.property
  let _ : IsProper (Proj.toSpecCoeff G) :=
    (A.relativeProjToBase_iff_forall_isAffineOpen @IsProper).mp inferInstance U hU
  let _ : CompactSpace (Proj G) :=
    QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecCoeff G)
  have hI := Proj.isInvertible_twistingSheaf_of_iSup_eq_top f hf hCov (1 : ℤ)
  let H' : InvertibleSheaf (Proj G) := ⟨Proj.twistingSheaf G 1,hI⟩
  have hAm : (LineBundleClass.mk H').IsAmple :=
    Proj.isAmple_twistingSheaf f hf hCov Nat.one_pos
  have hclass : LineBundleClass.pullback j (LineBundleClass.mk H) =
      LineBundleClass.mk H' :=
    A.pullback_relativeProjCover_f_mk_relativeProjTwistingSheaf ⟨U,hU⟩ 1 H.property hI
  have hJ : (LineBundleClass.pullback j (LineBundleClass.mk H)).IsAmple :=
    hclass.symm ▸ hAm
  have hRange : A.relativeProjToBase ⁻¹ᵁ U = j.opensRange :=
    A.relativeProjToBase_preimage ⟨U,hU⟩
  rw [hRange]
  exact (LineBundleClass.isAmple_pullback_iff_of_isOpenImmersion j (LineBundleClass.mk H)).mp hJ

theorem actual_native_hirzebruch_projective (k : Type u) [Field k] (h : ℕ) :
    let _ : (nativeHirzebruchSurface k h).Over (Spec (.of k)) :=
      ⟨nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))⟩
    (nativeHirzebruchSurface k h).IsProjectiveOver k := by
  let E := nativeHirzebruchRankTwo k h
  let F := nativeHirzebruchBundle k h
  let P := projectiveLine k
  let X := nativeHirzebruchSurface k h
  let π : X ⟶ P := nativeHirzebruchRuling k h
  let _ : X.Over (Spec (.of k)) := ⟨π ≫ (P ↘ Spec (.of k))⟩
  let _ : π.IsOver (Spec (.of k)) := ⟨rfl⟩
  let _ : P.IsProjectiveOver k := inferInstance
  let _ : F.obj.IsFinitePresentation := E.obj.property.2
  let _ : F.obj.IsFiniteType := inferInstance
  let _ : IsProper π := (actual_native_hirzebruch_smooth_proper_ruling k h).2.1
  have hAmple := actual_native_projective_bundle_relatively_ample F
  change X.IsProjectiveOver k
  exact Scheme.IsProjectiveOver.of_isRelativelyAmple k π hAmple

end
end BiranII.NativeHirzebruchProjectivity
