import EPIActualNativePullbackTensorCofinalIso

/-! Actual native restriction of the true selected weighted line on
the genuine attaching closed subscheme. The horizontal factor is a
unit there; the literal labelled hyperplane's positive twisting
isomorphism takes the remaining actual plane twist to the same P¹.
No alternate line or arbitrary transition model is substituted. -/
namespace BiranII.NativeSelectedAttachingLineTrace
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open BiranII.OriginalAttachingNativeTwistingIso BiranII.ProjectiveLabelledHyperplaneMap
open BiranII.OffSupportIdealModule
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "GL" => (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)
local notation "jL" => (projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)))

theorem actual_native_selected_attaching_line_trace
    {B E : Scheme.{u}} (b : B ⟶ E) (w : E ⟶ Proj GP)
    (D H : B.IdealSheafData) (L : B.Modules) (n : ℕ)
    (eR : D.subscheme ≅ Proj GL)
    (hRead : eR.hom ≫ jL = (D.subschemeι ≫ b) ≫ w)
    (hUnit : H.comap D.subschemeι = ⊤) (hH : HasNativeCofinalFrames H.sheaf)
    (eL : L ≅ siteTensor ((pullback b).obj ((pullback w).obj (Proj.twistingSheaf GP (n : ℤ)))) H.sheaf) :
    Nonempty ((pullback D.subschemeι).obj L ≅ (pullback eR.hom).obj (Proj.twistingSheaf GL (n : ℤ))) := by
  let T := Proj.twistingSheaf GP (n : ℤ)
  let T' := Proj.twistingSheaf GL (n : ℤ)
  let U := (pullback b).obj ((pullback w).obj T)
  let iR := D.subschemeι
  let xs : Option (Fin 2) → MvPolynomial (Option (Fin 2)) k := MvPolynomial.X
  have hxs : ∀ i, xs i ∈ GP 1 := fun i => MvPolynomial.X_mem_homogeneousSubmodule i
  have hCov : (⨆ i, Proj.basicOpen GP (xs i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top GP xs (MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) k).le
  have hT : HasNativeCofinalFrames T := proj_hasNativeCofinalFrames xs hxs hCov (n : ℤ)
  have hU : HasNativeCofinalFrames U := pullback_hasNativeCofinalFrames b _
    (pullback_hasNativeCofinalFrames w _ hT)
  obtain ⟨eTensor⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames iR U H.sheaf hU hH
  let eH := actual_off_support_ideal_module_pullback_unit H iR hUnit
  let eOuter : (pullback iR).obj L ≅ (pullback iR).obj U :=
    (pullback iR).mapIso eL ≪≫ eTensor ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight D.subscheme.sheaf
        (M := (pullback iR).obj U) eH ≪≫
      TauCeti.SheafOfModules.tensorProductUnitIsoRight D.subscheme.sheaf ((pullback iR).obj U)
  let eComp : (pullback iR).obj U ≅ (pullback ((iR ≫ b) ≫ w)).obj T :=
    (pullbackComp iR b).app ((pullback w).obj T) ≪≫ (pullbackComp (iR ≫ b) w).app T
  let eRead : (pullback ((iR ≫ b) ≫ w)).obj T ≅ (pullback eR.hom).obj ((pullback jL).obj T) :=
    (pullbackCongr hRead.symm).app T ≪≫ ((pullbackComp eR.hom jL).app T).symm
  let eTw : (pullback jL).obj T ≅ T' := originalLabelledAttachingTwistingIso (k := k) n
  exact ⟨eOuter ≪≫ eComp ≪≫ eRead ≪≫ (pullback eR.hom).mapIso eTw⟩

end
end BiranII.NativeSelectedAttachingLineTrace
