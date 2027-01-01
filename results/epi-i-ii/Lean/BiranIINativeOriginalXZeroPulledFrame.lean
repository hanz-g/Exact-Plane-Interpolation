import BiranIINativeChosenOpenBasisPullback
import EPIThinProjTwistLocalFrame
import EPIPaperICriticalProjectiveX0WeightFrame

/-! Pull back the actual distinguished X0^d frame, retaining its
specific basis section. The homogeneous coefficient on a true
inverse-image open is exactly the structural pullback of F/X0^d. -/
namespace BiranII.NativeOriginalXZeroPulledFrame
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativePulledSectionBasis EPI.ActualNativePullbackSections
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_XZero_frame_is_native_basis
    (k : Type u) [CommRing k] (d : ℕ) :
    NativeSectionBasis (Proj.twistingSheaf (planeGrading k) (d : ℤ))
      (XZeroOpen k) (xZeroFrame k d) := by
  let U := XZeroOpen k
  have hEq : xZeroFrame k d = Proj.twistingSheaf.epiThinChartGenerator
      (𝒜 := planeGrading k) (d : ℤ) (xZero k) (xZero_degree k) U le_rfl := by
    apply Proj.twistingSheaf.ext
    intro x
    have hp : (d : ℤ).toNat = d := by omega
    have hn : (-(d : ℤ)).toNat = 0 := by omega
    simp only [xZeroFrame,Proj.toTwistingSheaf_apply_apply,
      Proj.twistingSheaf.epiThinChartGenerator_apply,hp,hn,pow_zero]
    rfl
  rw [hEq]
  exact (Proj.twistingSheaf.epiThinChartSectionsLinearEquiv
    (𝒜 := planeGrading k) (d : ℤ) (xZero k) (xZero_degree k) U le_rfl).bijective

theorem actual_original_XZero_pulled_frame_coefficient
    (k : Type u) [CommRing k] (d : ℕ) {Y : Scheme.{u}}
    (f : Y ⟶ Proj (planeGrading k)) :
    let U := XZeroOpen k
    let V := f ⁻¹ᵁ U
    let L := Proj.twistingSheaf (planeGrading k) (d : ℤ)
    let Q := (pullback f).obj L
    let t := actualNativePullSection f L U (xZeroFrame k d)
    ∃ e : Γ(Q,V) ≃ₗ[Γ(Y,V)] Γ(Y,V),
      e t = 1 ∧ ∀ F : planeGrading k d,
        e (actualNativePullSection f L U (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
          (Proj.toTwistingSheaf (planeGrading k) (rfl : (d : ℤ) = d) ⊤ F))) =
          (f.app U).hom (xZeroScalar k F) := by
  intro U V L Q t
  have hT : NativeSectionBasis Q V t :=
    actual_native_chosen_open_basis_pulls U L
      (Proj.twistingSheaf.epiThinChartIso (𝒜 := planeGrading k)
        (d : ℤ) (xZero k) (xZero_degree k)) (xZeroFrame k d)
      (actual_original_XZero_frame_is_native_basis k d) f
  let m : Γ(Y,V) →ₗ[Γ(Y,V)] Γ(Q,V) :=
    { toFun := fun c => c • t
      map_add' := fun a b => add_smul a b t
      map_smul' := fun a b => mul_smul a b t }
  let e := (LinearEquiv.ofBijective m hT).symm
  refine ⟨e,?_,?_⟩
  · apply e.symm.injective
    change e.symm (e t) = (1 : Γ(Y,V)) • t
    rw [LinearEquiv.symm_apply_apply,one_smul]
  · intro F
    have hs := restrict_homogeneous_eq_true_frame_smul k F
    change e (actualNativePullSection f L U (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (Proj.toTwistingSheaf (planeGrading k) (rfl : (d : ℤ) = d) ⊤ F))) = _
    rw [hs,actualNativePullSection_mul]
    apply e.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    rfl

end
end BiranII.NativeOriginalXZeroPulledFrame
