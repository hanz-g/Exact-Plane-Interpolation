import BiranIINativePrincipalClosedLineAffineExact
import BiranIINativeClosedIdealLineExact

/-! Actual scalar multiplication by the global parameter gives
the left arrow of the closed restriction sequence. No global
surjectivity of closed restriction is asserted. -/
namespace BiranII.NativePrincipalClosedLineExact
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open BiranII.NativeBasisShortExact BiranII.NativePrincipalClosedLineAffineExact
open BiranII.NativeClosedLineDiagram BiranII.NativeCofinalSiteTensorFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_principal_closed_line_shortExact {X : Scheme.{u}}
    (I : X.IdealSheafData) (M : X.Modules) (hM : HasNativeCofinalFrames M) (τ : Γ(X,⊤))
    (hI : ∀ U : X.affineOpens, I.ideal U = Ideal.span {(X.presheaf.map U.val.leTop.op τ)})
    (hReg : ∀ U : X.affineOpens, Function.Injective (fun r : Γ(X,U.val) =>
      (X.presheaf.map U.val.leTop.op τ) * r)) :
    ∃ h : M.globalSectionsSmul τ ≫ nativePushPullLineUnit I.subschemeι M = 0,
      (ShortComplex.mk (M.globalSectionsSmul τ)
        (nativePushPullLineUnit I.subschemeι M) h).ShortExact := by
  let B := nativePushPullLine I.subschemeι M
  let f : M ⟶ M := M.globalSectionsSmul τ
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
    exact actual_native_principal_closed_line_affine_exact I M τ U.val e (hI U.val) (hReg U.val)
  have hz : f ≫ g = 0 := actual_native_basis_comp_zero f g D hD (fun U => (hL U).2.2)
  let S := ShortComplex.mk f g hz
  exact ⟨hz,actual_native_basis_shortExact S D hD (fun U => (hL U).1)
    (fun U => (hL U).2.2) (fun U => (hL U).2.1)⟩
end
end BiranII.NativePrincipalClosedLineExact
