import BiranIINativeClosedLineSourceIso
import BiranIINativeSchemeIsoPullbackCohomology
import BiranIINativeAttachingBinaryPrincipalPartsFlasque
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence

/-! A genuine nonnegative exceptional line restriction on the actual marked
surface preserves all H^(d+2) on multiplying the line by its literal
closed ideal. Unlike the thick-mark BASE theorem, the closed subscheme
here is the actual retained projective line inside the surface. The
native inclusion is identified exactly, and no claim about blowup
pullback along the surface morphism is made. -/
namespace BiranII.NativeRetainedExceptionalHigherIncrement
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeClosedIdealLineExact BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedLineSourceIso BiranII.NativeClosedImmersionCohomology
open BiranII.NativeSchemeIsoPullbackCohomology
open BiranII.NativeAttachingBinaryProjectiveFractions BiranII.NativeAttachingBinaryHOneZero
open BiranII.NativeAttachingBinaryPrincipalPartsFlasque
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_native_retained_exceptional_higher_increment
    (k : Type u) [Field k] {X R : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    (r : R ⟶ X) [IsClosedImmersion r] (J : X.IdealSheafData) (hJ : r.ker = J)
    (M : X.Modules) (hM : HasNativeCofinalFrames M) (n d : ℕ)
    (e : R ≅ Proj (attachingGrading k))
    (hGround : e.hom ≫ Proj.toSpecCoeff (R := k) (attachingGrading k) = r ≫ rX)
    (eLine : (Scheme.Modules.pullback r).obj M ≅
      (Scheme.Modules.pullback e.hom).obj (Proj.twistingSheaf (attachingGrading k) (n:ℤ))) :
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
    ∃ E : Cohomology (siteTensor M J.sheaf) (d+2) ≃ₗ[k] Cohomology M (d+2),
      ∀ x, E x = cohomologyMapBaseLinear k X (nativeIdealLineMultiplication J M) (d+2) x := by
  intro overX
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let P := Proj (attachingGrading k)
  let T := Proj.twistingSheaf (attachingGrading k) (n:ℤ)
  let _ : R.Over (Spec (CommRingCat.of k)) := ⟨r ≫ rX⟩
  let _ : P.Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) (attachingGrading k)⟩
  let _ : r.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let _ : e.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hGround⟩
  let j : J.subscheme ⟶ X := J.subschemeι
  have hk : r.ker = j.ker := hJ.trans J.ker_subschemeι.symm
  let t : R ⟶ J.subscheme := IsClosedImmersion.lift j r hk.ge
  have ht : t ≫ j = r := IsClosedImmersion.lift_fac j r hk.ge
  let _ : IsIso t := IsClosedImmersion.isIso_of_ker_eq r j t ht hk
  let eQ : nativePushPullLine j M ≅ nativePushPullLine r M :=
    nativeClosedLineIsoOfSourceIso (asIso t) j M ≪≫
      eqToIso (congrArg (fun f : R ⟶ X => nativePushPullLine f M) ht)
  obtain ⟨hz,hS⟩ := actual_native_closed_ideal_line_shortExact J M hM
  let S := ShortComplex.mk (nativeIdealLineMultiplication J M)
    (nativePushPullLineUnit J.subschemeι M) hz
  have hS₀ : S.ShortExact := hS
  have hQ (q : ℕ) (hT : Subsingleton (Cohomology T q)) :
      Subsingleton (Cohomology S.X₃ q) := by
    let u := cohomologyBaseLinearEquivOfIso k eQ q
    let v := nativeCohomologyPushforwardBaseLinearEquiv r k ((Scheme.Modules.pullback r).obj M) q
    let w := nativeSchemeIsoPullbackCohomologyEquiv k e T ((Scheme.Modules.pullback r).obj M) eLine q
    let F := u.trans (v.trans w)
    exact ⟨fun x y => F.injective (hT.elim _ _)⟩
  have h0 : Subsingleton (Cohomology S.X₃ (d+1)) := by
    cases d with
    | zero => exact hQ 1 (actual_native_attaching_binary_HOne_zero k n)
    | succ a => exact hQ (a+2) (actual_native_attaching_binary_higher_zero k (n:ℤ) a)
  have h1 : Subsingleton (Cohomology S.X₃ (d+2)) :=
    hQ (d+2) (actual_native_attaching_binary_higher_zero k (n:ℤ) d)
  let f := cohomologyMapBaseLinear k X S.f (d+2)
  have hf : Function.Bijective f := by
    simpa only [f,coe_cohomologyMapBaseLinear] using
      (cohomologyMap_f_bijective hS₀ (d+1) (d+2) rfl h0 h1)
  exact ⟨LinearEquiv.ofBijective f hf, fun x => rfl⟩

end
end BiranII.NativeRetainedExceptionalHigherIncrement
