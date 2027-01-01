import BiranIIOriginalPlaneNativeKernelPrimitive
import BiranIINativeThreeOrderedPairGluing
import BiranIINativeIntegralAffineQuotient
import BiranIINativeStandardProjectivePlaneIntegral
import EPIThinProjTwistLocalFrame

/-! For the actual native O(D) on the original plane, every genuine
short exact row starting with it has surjective global quotient-section
map. The three native frames give actual local lifts, and the checked
Laurent kernel cochain gives actual corrections and sheaf gluing.
No derived-cohomology infrastructure is imported here. -/
namespace BiranII.OriginalPlaneNativeGlobalQuotientLift
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProjectiveGlobalSectionOverlap
open BiranII.OriginalPlaneActualCechPrimitive BiranII.OriginalPlaneNativeKernelPrimitive
open BiranII.NativeThreeOrderedPairGluing BiranII.NativeKernelDifferenceCocycle
open BiranII.NativeIntegralAffineQuotient BiranII.NativeStandardProjectivePlaneIntegral
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem plane_global_quotient_lift_of_domain
    (k : Type u) [CommRing k] [IsDomain k] (D : ℤ)
    (M N : (Proj (planeGrading k)).Modules)
    (f : O k D ⟶ M) (g : M ⟶ N) (hfg : f ≫ g = 0)
    (hC : (ShortComplex.mk f g hfg).ShortExact) :
    Function.Surjective (g.app ⊤) := by
  let X := Proj (planeGrading k)
  let C := ShortComplex.mk f g hfg
  let _ : IsIntegral X := actual_native_coordinate_projective_space_integral (k := k) (0 : Fin 3)
  let _ : Mono C.f := hC.mono_f
  let _ : Epi C.g := hC.epi_g
  let U : Fin 3 → X.Opens := S k
  have hCov : (⨆ i, U i) = ⊤ := by
    change (⨆ i : Fin 3, Proj.basicOpen (planeGrading k) (MvPolynomial.X i)) = ⊤
    exact Proj.iSup_basicOpen_eq_top (planeGrading k) MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  have hA (i : Fin 3) : IsAffineOpen (U i) := by
    change IsAffineOpen (Proj.basicOpen (planeGrading k) (MvPolynomial.X i))
    exact Proj.isAffineOpen_basicOpen (planeGrading k) _ (MvPolynomial.X_mem_homogeneousSubmodule i) Nat.one_pos
  let E (i : Fin 3) : SheafOfModules.unit (U i).toScheme.ringCatSheaf ≅ (O k D).restrict (U i).ι :=
    Proj.twistingSheaf.epiThinChartIso (𝒜 := planeGrading k) D (MvPolynomial.X i)
      (MvPolynomial.X_mem_homogeneousSubmodule i)
  intro s
  let j (i : Fin 3) : U i ⟶ (⊤ : X.Opens) := homOfLE le_top
  have hT (i : Fin 3) : ∃ t : Γ(M,U i), g.app (U i) t = N.presheaf.map (j i).op s :=
    native_framed_affine_quotient_lifts_on_integral C hC.exact (U i) (hA i) (E i) _
  choose t ht using hT
  obtain ⟨c,hc,hCoc⟩ := actual_native_kernel_difference_cocycle C hC.exact U ⊤ j s t ht
  obtain ⟨d,h01,h02,h12⟩ := actual_original_plane_native_kernel_primitive k D c hCoc
  have h₀₁ : nativePairCorrection f (U 0) (U 1) (t 0) (t 1) (d 0) (d 1) :=
    (hc 0 1).symm.trans (congrArg (f.app (U 0 ⊓ U 1)) h01).symm
  have h₀₂ : nativePairCorrection f (U 0) (U 2) (t 0) (t 2) (d 0) (d 2) :=
    (hc 0 2).symm.trans (congrArg (f.app (U 0 ⊓ U 2)) h02).symm
  have h₁₂ : nativePairCorrection f (U 1) (U 2) (t 1) (t 2) (d 1) (d 2) :=
    (hc 1 2).symm.trans (congrArg (f.app (U 1 ⊓ U 2)) h12).symm
  exact actual_native_three_ordered_pair_gluing f g hfg U ⊤ j hCov.ge s t ht d h₀₁ h₀₂ h₁₂

theorem actual_original_plane_native_global_quotient_lift
    (k : Type u) [Field k] (D : ℤ)
    (M N : (Proj (planeGrading k)).Modules)
    (f : O k D ⟶ M) (g : M ⟶ N) (hfg : f ≫ g = 0)
    (hC : (ShortComplex.mk f g hfg).ShortExact) :
    Function.Surjective (g.app ⊤) :=
  plane_global_quotient_lift_of_domain k D M N f g hfg hC

end
end BiranII.OriginalPlaneNativeGlobalQuotientLift
