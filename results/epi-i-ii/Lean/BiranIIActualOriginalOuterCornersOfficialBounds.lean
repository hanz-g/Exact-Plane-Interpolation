import BiranIIActualOriginalOuterCornersHZero
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import BiranIINativeCofinalLineOfficialInvertible

/-! Same field-valued ordinary configuration bounds on the literal
official blowup. The finite base ideal-tensored Γ is obtained on the
actual proper Cartesian base-changed surface, using its genuine
invertible pullback line and native ideal inclusion. No inference of
the hidden module instance of the generated strict image is needed.
The existing same-image rank comparison transfers the inequalities. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection EPI.ActualNativeFrameTransport
open BiranII.NativeCofinalLineOfficialInvertible
open BiranII.JointGluing
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeOrderedCartesianMarkedSections
open BiranII.NativeOfficialOrdinaryMarkedWeightedSections
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_ordinary_bounds_at_official
    {k F : Type u} [Field k] [Field F] [Algebra k F]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of F))]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (.of F)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k F))))
    {ι : Type u} [Fintype ι]
    (t : Spec (.of F) ⟶ orderedPower (X ↘ Spec (.of k)) (Fintype.card ι))
    (ht : t ≫ orderedGround (X ↘ Spec (.of k)) (Fintype.card ι) =
      Spec.map (CommRingCat.ofHom (algebraMap k F)))
    (x : Spec (.of F))
    (hd : t x ∈ orderedDistinctOpen (X ↘ Spec (.of k)) (Fintype.card ι))
    (w : ι → ℕ) (D : InvertibleSheaf X) (bnd : ℤ)
    (h : ordinaryBoundsAt g H t ht x hd w D.obj bnd) :
    let m (a : ι) := configurationMark g H t ht a
    let Q := (Scheme.Modules.pullback g).obj D.obj
    let K : Y.IdealSheafData := ∏ a : ι, (m a).ker ^ w a
    let J : Y.IdealSheafData := ⨅ a : ι, (m a).ker
    let β := J.blowupToBase
    let _ : J.blowup.Over (Spec (.of F)) := ⟨β ≫ (Y ↘ Spec (.of F))⟩
    let L := siteTensor ((Scheme.Modules.pullback β).obj Q) (K.comap β).sheaf
    Module.Finite F Γ(L,⊤) ∧
      (Module.finrank F Γ(L,⊤) : ℤ) ≤ bnd ∧
      max ((Module.finrank k Γ(D.obj,⊤) : ℤ) - (jetLength w : ℤ)) 0 ≤
        (Module.finrank F Γ(L,⊤) : ℤ) ∧
      (Subsingleton (Cohomology D.obj 2) →
        max ((Module.finrank k (Cohomology D.obj 0) : ℤ) -
          (Module.finrank k (Cohomology D.obj 1) : ℤ) +
          (Module.finrank k (Cohomology D.obj 2) : ℤ) - (jetLength w : ℤ)) 0 ≤
        (Module.finrank F Γ(L,⊤) : ℤ)) := by
  classical
  intro m Q K J β overZ L
  let _ : J.blowup.Over (Spec (.of F)) := overZ
  unfold ordinaryBoundsAt at h
  obtain ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEt,hKer,_he,hr,_hf,hTop,hLow,hEuler⟩ := h
  let _ : IsProper (Y ↘ Spec (.of F)) :=
    MorphismProperty.of_isPullback (P := @IsProper) H inferInstance
  have hQFr : HasNativeCofinalFrames Q :=
    pullback_hasNativeCofinalFrames g D.obj (EPI.ExtRow.Thickening.frames_line D)
  let D' : InvertibleSheaf Y := ⟨Q,actual_native_cofinal_line_isInvertible Q hQFr⟩
  let _ : Q.IsFinitePresentation :=
    (actual_native_cofinal_line_finitePresentation_and_quasicoherent Q hQFr).1
  let _ : Module.Finite F (Cohomology Q 0) :=
    AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper F Q 0
  let _ : Module.Finite F Γ(D'.obj,⊤) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv F Y Q)
  have hBFin : Module.Finite F Γ(siteTensor Q K.sheaf,⊤) :=
    (actual_native_invertible_ideal_sections_antitone D' K K le_rfl).1
  have hOrd := actual_native_ordered_configuration_official_weighted_sections
    (k := k) (F := F) (X := X) (Y := Y) (ι := ι) g H t ht x hd w D
  have hEq : Module.finrank F Γ(L,⊤) = Module.finrank F Γ(siteTensor Q K.sheaf,⊤) :=
    hOrd.2.1
  have hEqZ : (Module.finrank F Γ(L,⊤) : ℤ) =
      (Module.finrank F Γ(siteTensor Q K.sheaf,⊤) : ℤ) :=
    congrArg (fun a : ℕ => (a : ℤ)) hEq
  rw [hr] at hTop hLow hEuler
  refine ⟨hOrd.2.2 hBFin,?_,?_,?_⟩
  · exact hEqZ.le.trans hTop
  · exact hLow.trans hEqZ.symm.le
  · intro h₂
    exact (hEuler h₂).trans hEqZ.symm.le


end
end BiranII.JointOrdinary
