import BiranIINativeBasisShortExact
import BiranIINativeClosedIdealLineAffineExact
import BiranIINativeCofinalSiteTensorFrame

/-! The actual weighted closed evaluation row for a native line. Its
left object is the actual named tensor with the original ideal sheaf
and its right object is the genuine pushforward of the closed pullback.
This is a native short exact sequence; global evaluation need not be
surjective and no claim about derived H¹ is made here. -/
namespace BiranII.NativeClosedIdealLineExact
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeBasisShortExact BiranII.NativeClosedIdealLineAffineExact
open BiranII.NativeIdealLineMultiplication BiranII.NativeClosedLineDiagram
open BiranII.NativeCofinalSiteTensorFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_closed_ideal_line_shortExact {X : Scheme.{u}}
    (I : X.IdealSheafData) (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    ∃ h : nativeIdealLineMultiplication I M ≫ nativePushPullLineUnit I.subschemeι M = 0,
      (ShortComplex.mk (nativeIdealLineMultiplication I M)
        (nativePushPullLineUnit I.subschemeι M) h).ShortExact := by
  let A := siteTensor M I.sheaf
  let B := nativePushPullLine I.subschemeι M
  let f : A ⟶ M := nativeIdealLineMultiplication I M
  let g : M ⟶ B := nativePushPullLineUnit I.subschemeι M
  let T := {U : X.affineOpens // Nonempty
    (SheafOfModules.unit U.val.toScheme.ringCatSheaf ≅ M.restrict U.val.ι)}
  let D : T → X.Opens := fun U => U.val.val
  have hD : Opens.IsBasis (Set.range D) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro V x hx
    obtain ⟨U,hUV,hxU,he⟩ := actual_affine_cofinal_native_frames M hM V x hx
    exact ⟨U.val,⟨⟨U,he⟩,rfl⟩,hxU,hUV⟩
  have hL (U : T) : Function.Injective (f.app (D U)) ∧
      Function.Surjective (g.app (D U)) ∧ Function.Exact (f.app (D U)) (g.app (D U)) := by
    obtain ⟨e⟩ := U.property
    exact actual_native_closed_ideal_line_affine_exact I M U.val e
  have hz : f ≫ g = 0 := actual_native_basis_comp_zero f g D hD (fun U => (hL U).2.2)
  let S := ShortComplex.mk f g hz
  exact ⟨hz,actual_native_basis_shortExact S D hD (fun U => (hL U).1)
    (fun U => (hL U).2.2) (fun U => (hL U).2.1)⟩

end
end BiranII.NativeClosedIdealLineExact
