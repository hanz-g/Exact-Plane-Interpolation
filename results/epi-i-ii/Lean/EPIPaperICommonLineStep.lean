import EPIPaperICommonLineSingleton

/-! On a line, multiplication by the degree-one factor is an isomorphism. Apply the subline theorem to the identity inclusion. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace


open EPI.Incidence.Coble.CurveEuler

open CategoryTheory.Limits
variable {M L : InvertibleSheaf X}
open scoped ZeroObject

structure LineChart (T : X.Modules) where
  dom : X.Opens
  affine : IsAffineOpen dom
  frame : LineFrame T dom

theorem line_basis (M : InvertibleSheaf X) :
    Opens.IsBasis (Set.range (LineChart.dom (T:=M.obj))) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {U x} hx => ?_
  obtain ⟨O,h,u,f,⟨w⟩⟩ := line_affine M hx
  exact ⟨O,⟨⟨O,h,w⟩,rfl⟩,u,f⟩

theorem power_mono (M : InvertibleSheaf X) (n : ℕ) :
    Mono (actual_native_symmetric_line_sheaf_mul (𝟙 M.obj) n) := by
  have : (0 : X.Modules).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_isZero (isZero_zero _)
  obtain ⟨_,e⟩ := actual_native_symmetric_line_sheaf_shortExact (𝟙 M.obj)
    (0 : M.obj ⟶ (0 : X.Modules)) _ (line_basis M) LineChart.affine
    (fun _ => Unit) (fun b => b.frame.basis) (fun _ => ())
    (fun b => b.frame.section₀) (fun b => b.frame.generator.symm)
    (fun b => b.frame.frame) (fun b => zero_onto M.obj b.dom)
    (fun b => b.frame.trivial_kernel) n
  exact e.mono_f

theorem power_isIso (M : InvertibleSheaf X) (n : ℕ) :
    IsIso (actual_native_symmetric_line_sheaf_mul (𝟙 M.obj) n) := by
  have := power_mono M n
  have : Epi (actual_native_symmetric_line_sheaf_mul (𝟙 M.obj) n) := by
    unfold actual_native_symmetric_line_sheaf_mul
    let e : M.obj ≅ symPow M.obj 1 := Iso.refl _ ≪≫ ((SheafOfModules.symmetricPowerOneIso X.sheaf).app M.obj).symm
    have h : Epi (show symPow M.obj n ⊗ symPow M.obj 1 ⟶ symPow M.obj (n+1) from
        SheafOfModules.symmetricPowerMul M.obj n 1) := SheafOfModules.epi_symmetricPowerMul M.obj n 1
    exact epi_comp' (inferInstanceAs (Epi (symPow M.obj n ◁ᵢ e).hom))
      h
  exact isIso_of_mono_of_epi _

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
