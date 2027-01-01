import BiranIINativeSelectedAttachingRigidTarget

/-! Transparent fixed native target Prop, for the original full
telescope with the identical ground and actual native restriction.
All closed trace and canonical projective-line conditions are unchanged. -/
namespace BiranII.NativeSelectedAttachingTargetComparison
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII.ProjectiveLabelledHyperplaneMap
open BiranII.NativeSelectedAttachingClosedIso BiranII.NativeSelectedAttachingLineTrace
open BiranII.NativeSelectedAttachingTargetFinrank BiranII.NativeClosedLineDiagram
open EPI.ActualNativeFrameTransport EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "GL" => (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)
local notation "jL" => (projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)))

open BiranII.NativeSelectedAttachingRigidTarget
def NativeAttachingTargetComparison
    {B E : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k)) (b : B ⟶ E) (w : E ⟶ Proj GP)
    (D H : B.IdealSheafData) (L : B.Modules) (n : ℕ) : Prop :=
    ∃ eR : D.subscheme ≅ Proj GL,
      eR.hom ≫ jL = (D.subschemeι ≫ b) ≫ w ∧ H.comap D.subschemeι = ⊤ ∧
      Nonempty ((pullback D.subschemeι).obj L ≅
        (pullback eR.hom).obj (Proj.twistingSheaf GL (n : ℤ))) ∧
      let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
      Module.finrank k Γ(nativePushPullLine D.subschemeι L,⊤) = n+1

theorem actual_native_selected_attaching_target_comparison
    {B E : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k)) (rE : E ⟶ Spec (CommRingCat.of k))
    (b : B ⟶ E) (w : E ⟶ Proj GP)
    (hIso : IsIso w) (hB : b ≫ rE = rB)
    (hGround : w ≫ Proj.toSpecCoeff (R := k) GP = rE)
    (D H : B.IdealSheafData) (L : B.Modules) (n : ℕ)
    (hD : ((Scheme.Hom.ker jL).comap w).comap b = D)
    (hH : HasNativeCofinalFrames H.sheaf)
    (eL : L ≅ siteTensor ((pullback b).obj ((pullback w).obj (Proj.twistingSheaf GP (n : ℤ)))) H.sheaf)
    (W : E.Opens) (off : W.toScheme ⟶ B)
    (HO : IsPullback (𝟙 W.toScheme) off W.ι b)
    (hW : (((Scheme.Hom.ker jL).comap w).support : Set ↥E) ⊆ W)
    (hOffH : H.comap off = ⊤) :
    NativeAttachingTargetComparison k rB b w D H L n :=
  actual_native_selected_attaching_rigid_target k rB rE b w hIso hB hGround D H L n hD hH eL W off HO hW hOffH

end
end BiranII.NativeSelectedAttachingTargetComparison
