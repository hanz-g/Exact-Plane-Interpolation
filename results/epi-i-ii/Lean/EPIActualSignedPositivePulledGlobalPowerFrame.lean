import EPIProjSignedHomogeneousShiftPower
import EPIActualNativeSectionFrameRestrictionIdentity

/-! The actual nonnegative signed chart frame, pulled to any native
scheme and restricted further, is the restriction of the pullback
of the literal homogeneous coordinate-power global section. -/
noncomputable section
namespace EPI.ProjSignedHomogeneousShift
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualPullbackOpenFrame EPI.ActualNativePulledFrameUnit
open EPI.ActualNativePullbackSections EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativeSectionSubopenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {A : Type u} {σ : Type*}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable {G : ℕ → σ} [GradedRing G]

theorem actual_signed_positive_chart_frame_is_global_power
    (n : ℕ) (s : A) (hs : s ∈ G 1) :
    let U := Proj.basicOpen G s
    let M := Proj.twistingSheaf G (n : ℤ)
    let t : G n := ⟨s^n,by simpa using SetLike.pow_mem_graded n hs⟩
    ambientCompatibleFrameSection M U (signedNativeChartFrame G hs U le_rfl (n : ℤ)) =
      M.presheaf.map U.leTop.op (Proj.toTwistingSheaf G (rfl : (n:ℤ)=(n:ℤ)) ⊤ t) := by
  let U := Proj.basicOpen G s
  let M := Proj.twistingSheaf G (n : ℤ)
  let c := Proj.twistingSheaf.epiThinChartGenerator (𝒜 := G) (n : ℤ) s hs U le_rfl
  let t : G n := ⟨s^n,by simpa using SetLike.pow_mem_graded n hs⟩
  have hA : ambientCompatibleFrameSection M U (signedNativeChartFrame G hs U le_rfl (n : ℤ)) = c := by
    unfold signedNativeChartFrame
    exact actual_section_frame_ambient_value _ _ _ _
  exact hA.trans ((Proj.epiThinChartGenerator_nat_eq_toTwistingSheaf n s hs U le_rfl).trans
    (Proj.res_toTwistingSheaf (rfl : (n:ℤ)=(n:ℤ)) U.leTop t).symm)

theorem actual_signed_positive_pulled_chart_frame_is_global_power
    {X : Scheme.{u}} (f : X ⟶ Proj G) (n : ℕ) (s : A) (hs : s ∈ G 1)
    (V : X.Opens) (hV : V ≤ f ⁻¹ᵁ Proj.basicOpen G s) :
    let U := Proj.basicOpen G s
    let M := Proj.twistingSheaf G (n : ℤ)
    let P := (pullback f).obj M
    let t : G n := ⟨s^n,by simpa using SetLike.pow_mem_graded n hs⟩
    let e := signedNativeChartFrame G hs U le_rfl (n : ℤ)
    ambientCompatibleFrameSection P V (restrictNativeFrame P (homOfLE hV) (pullbackOpenFrame f U M e)) =
      P.presheaf.map V.leTop.op
        (actualNativePullSection f M ⊤ (Proj.toTwistingSheaf G (rfl : (n:ℤ)=(n:ℤ)) ⊤ t)) := by
  let U := Proj.basicOpen G s
  let M := Proj.twistingSheaf G (n : ℤ)
  let P := (pullback f).obj M
  let t : G n := ⟨s^n,by simpa using SetLike.pow_mem_graded n hs⟩
  let c := Proj.toTwistingSheaf G (rfl : (n:ℤ)=(n:ℤ)) ⊤ t
  let e := signedNativeChartFrame G hs U le_rfl (n : ℤ)
  let E := pullbackOpenFrame f U M e
  let z : Γ(P,(⊤ : X.Opens)) := actualNativePullSection f M ⊤ c
  have h₁ : ambientCompatibleFrameSection P (f ⁻¹ᵁ U) E =
      P.presheaf.map (homOfLE (show f ⁻¹ᵁ U ≤ ⊤ from le_top)).op z :=
    (actual_pullback_open_frame_ambient_section f U M e).trans
      ((congrArg (actualNativePullSection f M U) (actual_signed_positive_chart_frame_is_global_power n s hs)).trans
        (actualNativePullSection_restrict f M U.leTop c))
  have h₂ : ambientCompatibleFrameSection P V (restrictNativeFrame P (homOfLE hV) E) =
      P.presheaf.map (homOfLE hV).op (ambientCompatibleFrameSection P (f ⁻¹ᵁ U) E) :=
    (congrArg (ambientCompatibleFrameSection P V) (over_site_and_direct_native_subopen_frame_eq hV P E)).trans
      (native_direct_subopen_frame_ambient_section P hV E)
  have hh : (homOfLE hV : V ⟶ f ⁻¹ᵁ U) ≫ homOfLE le_top = V.leTop := Subsingleton.elim _ _
  have h₃ : P.presheaf.map (homOfLE hV).op
      (P.presheaf.map (homOfLE (show f ⁻¹ᵁ U ≤ ⊤ from le_top)).op z) =
      P.presheaf.map V.leTop.op z := by
    let a : V ⟶ f ⁻¹ᵁ U := homOfLE hV
    let b : f ⁻¹ᵁ U ⟶ (⊤ : X.Opens) := homOfLE le_top
    have hab : a ≫ b = V.leTop := hh
    have hOp : b.op ≫ a.op = V.leTop.op := by rw [← op_comp,hab]
    have hc : P.presheaf.map b.op ≫ P.presheaf.map a.op =
        P.presheaf.map V.leTop.op :=
      (P.presheaf.map_comp b.op a.op).symm.trans
        (congrArg P.presheaf.map hOp)
    exact ConcreteCategory.congr_hom hc z
  exact h₂.trans ((congrArg (P.presheaf.map (homOfLE hV).op) h₁).trans h₃)

end EPI.ProjSignedHomogeneousShift
