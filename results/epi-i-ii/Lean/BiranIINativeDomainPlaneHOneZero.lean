import BiranIIOriginalPlaneNativeGlobalQuotientLift
import BiranIINativeHOneGlobalCokernel
import BiranIINativeGenericPointLineFlasque
import BiranIINativeIsoUniversalQuotientLift
import EPIActualNativeFrameTransport

/-! Native signed-degree H¹ on the literal polynomial projective plane
over an arbitrary integral coefficient ring. The original Laurent
primitive is already ring-polymorphic; the integral affine quotient
lifts and the actual ground-linear derived cokernel require no field
operations. This includes the unweighted plane over the complete DVR,
not the weighted two-blowup family. -/
namespace BiranII.NativeDomainPlaneHOneZero
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProjectiveGlobalSectionOverlap
open BiranII.OriginalPlaneActualCechPrimitive BiranII.OriginalPlaneNativeKernelPrimitive
open BiranII.NativeThreeOrderedPairGluing BiranII.NativeKernelDifferenceCocycle
open BiranII.NativeIntegralAffineQuotient BiranII.NativeStandardProjectivePlaneIntegral
open BiranII.NativeIsoUniversalQuotientLift
open BiranII.NativeGenericPointLineResolution BiranII.NativeGenericPointLineFlasque
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeHOneGlobalCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_native_domain_plane_global_quotient_lift
    (k : Type u) [CommRing k] [IsDomain k] (D : ℤ)
    (M N : (Proj (planeGrading k)).Modules)
    (f : O k D ⟶ M) (g : M ⟶ N) (hfg : f ≫ g = 0)
    (hC : (ShortComplex.mk f g hfg).ShortExact) :
    Function.Surjective (g.app ⊤) :=
  BiranII.OriginalPlaneNativeGlobalQuotientLift.plane_global_quotient_lift_of_domain k D M N f g hfg hC


private theorem native_domain_quotient_lift_HOne_zero
    (k : Type u) [CommRing k] {E : Scheme.{u}} [E.Over (Spec (CommRingCat.of k))]
    [IsIntegral E] (Q : E.Modules) (hQ : HasNativeCofinalFrames Q)
    (hLift : NativeUniversalQuotientLift Q) : Subsingleton (Cohomology Q 1) := by
  let S := nativeGenericLineResolutionRow Q
  have hS : S.ShortExact := actual_native_generic_line_resolution_shortExact Q hQ
  have h₂ : Subsingleton (Cohomology S.X₂ 1) :=
    actual_native_flasque_HOne_subsingleton S.X₂ (actual_native_generic_line_middle_isFlasque Q)
  have hSur : Function.Surjective (nativeActualGroundSectionsMap k S.g) :=
    hLift S.f S.g S.zero hS
  let f := nativeActualGroundSectionsMap k S.g
  let e := actualNativeHOneGlobalCokernelOfAcyclicMiddle k S hS h₂
  have hZero (x : Γ(S.X₃,⊤) ⧸ LinearMap.range f) : x = 0 := by
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range f) x
    exact (Submodule.Quotient.mk_eq_zero (p := LinearMap.range f)).mpr
      (LinearMap.mem_range.mpr (hSur y))
  exact ⟨fun a b => e.symm.injective ((hZero (e.symm a)).trans (hZero (e.symm b)).symm)⟩


theorem actual_native_domain_plane_signed_HOne_zero (k : Type u) [CommRing k] [IsDomain k] (D : ℤ) :
    Subsingleton (Cohomology (Proj.twistingSheaf (planeGrading k) D) 1) := by
  let P := Proj (planeGrading k)
  let _ : P.Over (Spec (CommRingCat.of k)) :=
    ⟨Proj.toSpecCoeff (R := k) (planeGrading k)⟩
  let _ : IsIntegral P := actual_native_coordinate_projective_space_integral (k := k) (0 : Fin 3)
  let O := Proj.twistingSheaf (planeGrading k) D
  have hCov : (⨆ i : Fin 3, Proj.basicOpen (planeGrading k) (MvPolynomial.X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (planeGrading k) MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  have hO : HasNativeCofinalFrames O :=
    proj_hasNativeCofinalFrames (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) k)
      (fun i => MvPolynomial.X_mem_homogeneousSubmodule i) hCov D
  have hLift : NativeUniversalQuotientLift O := by
    intro M N f g hfg hC
    exact actual_native_domain_plane_global_quotient_lift k D M N f g hfg hC
  exact native_domain_quotient_lift_HOne_zero k O hO hLift


end
end BiranII.NativeDomainPlaneHOneZero
