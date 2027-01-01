import BiranIINativeOriginalXZeroPulledFrame

/-! On a map landing entirely in the actual X0 open, the same
chosen basis gives a global coordinate isomorphism for the true
pulled line. The actual global adjunction unit of a homogeneous
section has its native scalar coefficient. -/
namespace BiranII.NativeOriginalXZeroPulledTopFrame
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativePulledSectionBasis BiranII.NativeOriginalXZeroPulledFrame
open EPI.ActualNativePullbackSections EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

private theorem native_basis_to_top
    {Y : Scheme.{u}} {M : Y.Modules} {V : Y.Opens} (h : V = ⊤)
    (t : Γ(M,V)) (ht : NativeSectionBasis M V t) :
    NativeSectionBasis M (⊤ : Y.Opens) (M.presheaf.map (homOfLE h.ge).op t) := by
  subst V
  simpa using ht

theorem actual_original_XZero_pulled_top_frame
    (k : Type u) [CommRing k] (d : ℕ) {Y : Scheme.{u}}
    (f : Y ⟶ Proj (planeGrading k)) (h : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ XZeroOpen k) :
    let L := Proj.twistingSheaf (planeGrading k) (d : ℤ)
    let Q := (pullback f).obj L
    ∃ e : Γ(Q,⊤) ≃ₗ[Γ(Y,⊤)] Γ(Y,⊤),
      ∀ F : planeGrading k d,
        e (((pullbackPushforwardAdjunction f).unit.app L).app ⊤
          (Proj.toTwistingSheaf (planeGrading k) (rfl : (d : ℤ) = d) ⊤ F)) =
          (f.appLE (XZeroOpen k) ⊤ h).hom (xZeroScalar k F) := by
  intro L Q
  let U := XZeroOpen k
  let t := actualNativePullSection f L U (xZeroFrame k d)
  let t₀ := actualNativePullSectionLE f L U ⊤ h (xZeroFrame k d)
  have hT : NativeSectionBasis Q (f ⁻¹ᵁ U) t :=
    actual_native_chosen_open_basis_pulls U L
      (Proj.twistingSheaf.epiThinChartIso (𝒜 := planeGrading k)
        (d : ℤ) (xZero k) (xZero_degree k)) (xZeroFrame k d)
      (actual_original_XZero_frame_is_native_basis k d) f
  have hT₀ : NativeSectionBasis Q (⊤ : Y.Opens) t₀ :=
    native_basis_to_top (le_antisymm le_top h) t hT
  let m : Γ(Y,⊤) →ₗ[Γ(Y,⊤)] Γ(Q,⊤) :=
    { toFun := fun c => c • t₀
      map_add' := fun a b => add_smul a b t₀
      map_smul' := fun a b => mul_smul a b t₀ }
  let e := (LinearEquiv.ofBijective m hT₀).symm
  refine ⟨e,?_⟩
  intro F
  let s := Proj.toTwistingSheaf (planeGrading k) (rfl : (d : ℤ) = d) ⊤ F
  have hcomp := actualNativePullSectionLE_restrict_target f L
    (le_top : U ≤ ⊤) ⊤ h s
  have hg : actualNativePullSectionLE f L ⊤ ⊤
      (h.trans ((TopologicalSpace.Opens.map f.base).map (homOfLE (le_top : U ≤ ⊤))).le) s =
      ((pullbackPushforwardAdjunction f).unit.app L).app ⊤ s := by
    simp [actualNativePullSectionLE]
    rfl
  have hres : L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s =
      xZeroScalar k F • xZeroFrame k d :=
    restrict_homogeneous_eq_true_frame_smul k F
  have hval : actualNativePullSectionLE f L U ⊤ h (xZeroScalar k F • xZeroFrame k d) =
      ((f.appLE U ⊤ h).hom (xZeroScalar k F)) • t₀ := by
    unfold actualNativePullSectionLE
    rw [actualNativePullSection_mul,Q.map_smul]
    rfl
  have h' : ((pullbackPushforwardAdjunction f).unit.app L).app ⊤ s =
      ((f.appLE U ⊤ h).hom (xZeroScalar k F)) • t₀ :=
    hg.symm.trans (hcomp.symm.trans ((congrArg (actualNativePullSectionLE f L U ⊤ h) hres).trans hval))
  change e (((pullbackPushforwardAdjunction f).unit.app L).app ⊤ s) = _
  rw [h']
  apply e.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  rfl

end
end BiranII.NativeOriginalXZeroPulledTopFrame
