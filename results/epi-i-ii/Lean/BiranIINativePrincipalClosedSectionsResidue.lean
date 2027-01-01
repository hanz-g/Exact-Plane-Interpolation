import BiranIINativePrincipalClosedLineExact
import BiranIINativeGroundSectionsKernel

/-! The genuine residue map on ordinary sections is injective
after quotienting by the actual global scalar τ, with the same
closed pullback of M and its original ground action. -/
namespace BiranII.NativePrincipalClosedSectionsResidue
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open BiranII.NativePrincipalClosedLineExact BiranII.NativeClosedLineDiagram
open BiranII.NativeGroundSectionsKernel BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_principal_closed_sections_residue_injection
    (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    (I : X.IdealSheafData) [I.subscheme.Over (Spec (CommRingCat.of k))]
    [I.subschemeι.IsOver (Spec (CommRingCat.of k))]
    (M : X.Modules) (hM : HasNativeCofinalFrames M) (τ : Γ(X,⊤))
    (hI : ∀ U : X.affineOpens, I.ideal U = Ideal.span {(X.presheaf.map U.val.leTop.op τ)})
    (hReg : ∀ U : X.affineOpens, Function.Injective (fun r : Γ(X,U.val) =>
      (X.presheaf.map U.val.leTop.op τ) * r)) :
    let T := nativeActualGroundSectionsMap k (M.globalSectionsSmul τ)
    ∃ e : (Γ(M,⊤) ⧸ T.range) →ₗ[k] Γ((pullback I.subschemeι).obj M,⊤),
      Function.Injective e ∧
      ∀ x : Γ(M,⊤), e (T.range.mkQ x) =
        nativeActualPushforwardGlobalSectionsEquiv k I.subschemeι ((pullback I.subschemeι).obj M)
          (nativeActualGroundSectionsMap k (nativePushPullLineUnit I.subschemeι M) x) := by
  let T := nativeActualGroundSectionsMap k (M.globalSectionsSmul τ)
  let β := nativeActualGroundSectionsMap k (nativePushPullLineUnit I.subschemeι M)
  obtain ⟨hz,hS⟩ := actual_native_principal_closed_line_shortExact I M hM τ hI hReg
  let S := ShortComplex.mk (M.globalSectionsSmul τ)
    (nativePushPullLineUnit I.subschemeι M) hz
  obtain ⟨e,he⟩ := actual_native_ground_sections_kernel k S hS
  have hKer : T.range = LinearMap.ker β := by
    apply le_antisymm
    · intro x hx
      obtain ⟨z,hz⟩ := LinearMap.mem_range.mp hx
      have hE : (e z).val = T z := he z
      rw [← hz,← hE]
      exact (e z).property
    · intro x hx
      let z : LinearMap.ker β := ⟨x,hx⟩
      obtain ⟨y,hy⟩ := e.surjective z
      exact LinearMap.mem_range.mpr ⟨y,(he y).symm.trans
        (congrArg (fun a : LinearMap.ker β => a.val) hy)⟩
  let Q := T.range.liftQ β hKer.le
  have hQ : Function.Injective Q := LinearMap.ker_eq_bot.mp
    (Submodule.ker_liftQ_eq_bot' _ _ hKer)
  let P := nativeActualPushforwardGlobalSectionsEquiv k I.subschemeι ((pullback I.subschemeι).obj M)
  exact ⟨P.toLinearMap.comp Q,P.injective.comp hQ,fun x => rfl⟩
end
end BiranII.NativePrincipalClosedSectionsResidue
