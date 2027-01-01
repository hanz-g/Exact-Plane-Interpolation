import BiranIINativePrincipalClosedSectionsResidue
import BiranIINativeLineGlobalSectionsTauSeparated
import EPIPowerSeriesFiniteFromResidue
import EPIActualSpecGlobalScalar

/-! The native global sections on a scheme over the complete DVR
are finite over that DVR once their real closed-fibre sections
are finite, using the exact scalar quotient injection and a
Krull-separated frame on the same original scheme. -/
namespace BiranII.NativeFormalLineSectionsFinite
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSpecGlobalScalar
open BiranII.NativePrincipalClosedSectionsResidue BiranII.NativeLineGlobalSectionsTauSeparated
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)

theorem actual_native_formal_line_sections_finite
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of A))] [X.Over (Spec (CommRingCat.of k))]
    [IsIntegral X] [IsLocallyNoetherian X]
    (hBase : (X ↘ Spec (CommRingCat.of A)) ≫
      Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* A)) = (X ↘ Spec (CommRingCat.of k)))
    (I : X.IdealSheafData) [I.subscheme.Over (Spec (CommRingCat.of k))]
    [I.subschemeι.IsOver (Spec (CommRingCat.of k))]
    (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (hI : ∀ U : X.affineOpens, I.ideal U = Ideal.span
      {(X.presheaf.map U.val.leTop.op (baseRingToGlobalSections A X (PowerSeries.X : A)))})
    (hReg : ∀ U : X.affineOpens, Function.Injective (fun r : Γ(X,U.val) =>
      (X.presheaf.map U.val.leTop.op (baseRingToGlobalSections A X (PowerSeries.X : A))) * r))
    (x : X) (hx : x ∉ X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A)))
    (hZ : FiniteDimensional k Γ((pullback I.subschemeι).obj M,⊤)) :
    Module.Finite A Γ(M,⊤) := by
  let τ := baseRingToGlobalSections A X (PowerSeries.X : A)
  let T := nativeActualGroundSectionsMap k (M.globalSectionsSmul τ)
  let p := (X ↘ Spec (CommRingCat.of A))
  have hC (c : k) (s : Γ(M,⊤)) : PowerSeries.C c • s = c • s := by
    have e : baseRingToGlobalSections A X (PowerSeries.C c) = baseRingToGlobalSections k X c :=
      (RingHom.congr_fun (coefficient_comp p (PowerSeries.C : k →+* A)) c).trans
        (congrArg (fun q : X ⟶ Spec (CommRingCat.of k) => coefficient q c) hBase)
    exact (base_smul_globalSections A X M (PowerSeries.C c) s).trans
      ((congrArg (fun r : Γ(X,⊤) => r • s) e).trans (base_smul_globalSections k X M c s).symm)
  have hX (s : Γ(M,⊤)) : (PowerSeries.X : A) • s = T s :=
    (base_smul_globalSections A X M PowerSeries.X s).trans (globalSectionsSmul_app_top_apply M τ s).symm
  obtain ⟨e,he,_⟩ := actual_native_principal_closed_sections_residue_injection k I M hM τ hI hReg
  have hSep (s : Γ(M,⊤)) (h : ∀ n : ℕ, ∃ y : Γ(M,⊤), (PowerSeries.X : A)^n • y = s) :
      s = 0 := by
    apply actual_native_line_global_sections_tau_separated M hM τ x hx s
    intro n
    obtain ⟨y,hy⟩ := h n
    have hp : baseRingToGlobalSections A X ((PowerSeries.X : A)^n) = τ^n :=
      map_pow (baseRingToGlobalSections A X) PowerSeries.X n
    exact ⟨y,(congrArg (fun r : Γ(X,⊤) => r • y) hp.symm).trans
      ((base_smul_globalSections A X M ((PowerSeries.X : A)^n) y).symm.trans hy)⟩
  exact EPI.PowerSeriesSeparatedNakayama.finite_of_injective_mod_X_quotient_of_separated
    T hC hX e he hZ hSep
end
end BiranII.NativeFormalLineSectionsFinite
