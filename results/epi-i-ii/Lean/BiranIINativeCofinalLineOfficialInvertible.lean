import EPIActualNativeNamedDualTensorIso
import TauCeti.AlgebraicGeometry.LineBundle.Basic

/-! Connect the already used actual cofinal rank-one frame predicate
to the pinned official invertible sheaf property, via its literal
open-cover characterization. The line, restrictions and original
scheme are unchanged. -/
namespace BiranII.NativeCofinalLineOfficialInvertible
open AlgebraicGeometry CategoryTheory TopologicalSpace
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_cofinal_line_isInvertible
    {X : Scheme.{u}} (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := by
  classical
  have h (x : X) : ∃ U : X.Opens, x ∈ U ∧ Nonempty
      (SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι) := by
    obtain ⟨V,_,hx,e⟩ := hM ⊤ x (Opens.mem_top x)
    exact ⟨V,hx,e⟩
  choose U hx e using h
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover
      (X := X) (M := M)).mpr
    ⟨X,U,TopologicalSpace.IsOpenCover.mk
      (top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,hx x⟩),e⟩

theorem actual_native_cofinal_line_finitePresentation_and_quasicoherent
    {X : Scheme.{u}} (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    M.IsFinitePresentation ∧ M.IsQuasicoherent := by
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M :=
    actual_native_cofinal_line_isInvertible M hM
  exact ⟨inferInstance,inferInstance⟩

end
end BiranII.NativeCofinalLineOfficialInvertible
