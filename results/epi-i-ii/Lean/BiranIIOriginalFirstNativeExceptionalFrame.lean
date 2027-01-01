import BiranIIOriginalFirstNativeReesPivotRegular
import Mathlib.Algebra.Algebra.Bilinear

/-! The actual local Cartier frames on the first native Rees charts.
For the original exceptional ideal, the frame sends 1 to the actual
pivot. A second marked generator has coefficient the true native
ratio. These identities occur before restriction as a module. -/
namespace BiranII.OriginalFirstNativeExceptionalFrame
open reesAlgebra HomogeneousLocalization
open BiranII.OriginalFirstNativeReesPivotRegular BiranII.OriginalFirstNativeReesOverlapRatios
set_option autoImplicit false
noncomputable section
universe u

private def regularIdealFrame {B : Type u} [CommRing B] (x : B) (hx : IsLeftRegular x) :
    B ≃ₗ[B] Ideal.span ({x} : Set B) := by
  let f : B →ₗ[B] B := LinearMap.mulLeft B x
  let g : B →ₗ[B] Ideal.span ({x} : Set B) :=
    LinearMap.codRestrict (Ideal.span ({x} : Set B)) f (fun t => Ideal.mem_span_singleton.mpr ⟨t, rfl⟩)
  have hi : Function.Injective g := by
    intro a b h
    exact hx (congrArg (fun z : Ideal.span ({x} : Set B) => (z : B)) h)
  have hs : Function.Surjective g := by
    intro t
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp t.property
    exact ⟨y, Subtype.ext hy.symm⟩
  exact LinearEquiv.ofBijective g ⟨hi, hs⟩

private theorem regular_ideal_frame_apply {B : Type u} [CommRing B] (x : B) (hx : IsLeftRegular x)
    (r : B) : (regularIdealFrame x hx r : B) = x * r := rfl

variable {A : Type u} [CommRing A] (J : Ideal A) {a b : A} (ha : a ∈ J) (hb : b ∈ J)

abbrev firstNativeExceptionalFrameRing :=
  Away (reesAlgebra.grade J) (reesAlgebra.monomialDegreeOne ha)

abbrev firstNativeExceptionalFrameCoeff : A →+* firstNativeExceptionalFrameRing J ha :=
  algebraMap A _

local notation "Bₐ" => (firstNativeExceptionalFrameRing J ha)
local notation "cₐ" => (firstNativeExceptionalFrameCoeff J ha)
local notation "Jₐ" => (J.map cₐ)

theorem actual_first_native_exceptional_frame_principal :
    Jₐ = Ideal.span ({cₐ a} : Set Bₐ) := by
  apply le_antisymm
  · apply (Ideal.map_le_iff_le_comap).mpr
    intro b hb
    change cₐ b ∈ Ideal.span ({cₐ a} : Set Bₐ)
    exact Ideal.mem_span_singleton.mpr ⟨firstNativeReesRatio J ha hb,
      (actual_first_native_rees_pivot_regular_and_ratio_product J ha hb).2.symm⟩
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem cₐ ha)

def originalFirstNativeExceptionalFrame : Bₐ ≃ₗ[Bₐ] Jₐ :=
  (regularIdealFrame (cₐ a)
      (actual_first_native_rees_pivot_regular_and_ratio_product J ha ha).1).trans
    (LinearEquiv.ofEq _ _ (actual_first_native_exceptional_frame_principal J ha).symm)

theorem actual_first_native_exceptional_frame_apply (r : Bₐ) :
    (originalFirstNativeExceptionalFrame J ha r : Bₐ) = cₐ a * r := by
  simpa only [originalFirstNativeExceptionalFrame, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply] using
    (@regular_ideal_frame_apply Bₐ inferInstance (cₐ a)
      (actual_first_native_rees_pivot_regular_and_ratio_product J ha ha).1 r)

theorem actual_first_native_exceptional_frame_pivot :
    (originalFirstNativeExceptionalFrame J ha 1 : Bₐ) = cₐ a := by
  exact (actual_first_native_exceptional_frame_apply J ha (1 : Bₐ)).trans
    (show (cₐ a : Bₐ) * (1 : Bₐ) = cₐ a from mul_one (cₐ a))

theorem actual_first_native_exceptional_frame_other_generator :
    originalFirstNativeExceptionalFrame J ha (firstNativeReesRatio J ha hb) =
      ⟨cₐ b, Ideal.mem_map_of_mem cₐ hb⟩ := by
  apply Subtype.ext
  exact (actual_first_native_exceptional_frame_apply J ha _).trans
    (actual_first_native_rees_pivot_regular_and_ratio_product J ha hb).2

end
end BiranII.OriginalFirstNativeExceptionalFrame
