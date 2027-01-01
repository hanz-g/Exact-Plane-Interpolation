import BiranIINativeSelectedAttachingClosedIso
import BiranIINativeSelectedAttachingLineTrace
import BiranIINativeSelectedAttachingTargetFinrank

/-! Rigid native consumer of the actual selected attaching geometry:
the same B,E,D,H,L and original ground projections are retained.
The canonical attaching line isomorphism, closed trace and target
dimension are obtained on one geometry witness. No H1 claim. -/
namespace BiranII.NativeSelectedAttachingRigidTarget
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

theorem actual_native_selected_attaching_rigid_target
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
    ∃ eR : D.subscheme ≅ Proj GL,
      eR.hom ≫ jL = (D.subschemeι ≫ b) ≫ w ∧ H.comap D.subschemeι = ⊤ ∧
      Nonempty ((pullback D.subschemeι).obj L ≅
        (pullback eR.hom).obj (Proj.twistingSheaf GL (n : ℤ))) ∧
      let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
      Module.finrank k Γ(nativePushPullLine D.subschemeι L,⊤) = n+1 := by
  let _ : IsIso w := hIso
  obtain ⟨eR,hRead,hUnit⟩ :=
    actual_native_selected_attaching_closed_iso k b w D H hD W off HO hW hOffH
  obtain ⟨eTrace⟩ := actual_native_selected_attaching_line_trace k b w D H L n eR hRead hUnit hH eL
  exact ⟨eR,hRead,hUnit,⟨eTrace⟩,
    actual_native_selected_attaching_target_finrank k rB rE b w hB hGround D L n eR hRead eTrace⟩
end
end BiranII.NativeSelectedAttachingRigidTarget
