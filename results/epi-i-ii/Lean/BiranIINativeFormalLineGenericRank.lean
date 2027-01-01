import BiranIINativeFormalLineSectionsFinite
import BiranIINativeFormalGenericOpenCoefficients
import BiranIINativeLineGenericSectionsFraction
import BiranIINativeDVRLineGlobalSectionsTorsionFree
import EPIPowerSeriesFreeResidue
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.TensorProduct.Finite

/-! Actual complete-DVR upper bound for the native line. The
generic open is the genuine cartesian fraction fibre (actual q),
its Γ is localized from the exact original global sections,
and the residue quotient injects into the actual closed-line Γ.
This is not global Zariski semicontinuity and still requires
the explicit original geometric hypotheses. -/
namespace BiranII.NativeFormalLineGenericRank
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSpecGlobalScalar
open BiranII.NativeFormalLineSectionsFinite BiranII.NativePrincipalClosedSectionsResidue
open BiranII.NativeFormalGenericOpenCoefficients BiranII.NativeLineGenericSectionsFraction
open BiranII.NativeDVRLineGlobalSectionsTorsionFree BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)
local notation "L" => (FractionRing (PowerSeries k))

theorem actual_native_formal_line_generic_finrank_le_closed
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of A))] [X.Over (Spec (CommRingCat.of k))]
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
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
    (hD : ((X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A)) : X.Opens) : Set X).Nonempty)
    (hZ : FiniteDimensional k Γ((Scheme.Modules.pullback I.subschemeι).obj M,⊤)) :
    let D := X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A))
    ∃ q : D.toScheme ⟶ Spec (CommRingCat.of L),
      IsPullback q D.ι (Spec.map (CommRingCat.ofHom (algebraMap A L)))
        (X ↘ Spec (CommRingCat.of A)) ∧
      letI : Module L Γ(M,D) := Module.compHom Γ(M,D) (D.topIso.hom.hom.comp (coefficient q))
      FiniteDimensional L Γ(M,D) ∧
      Module.finrank L Γ(M,D) ≤ Module.finrank k Γ((Scheme.Modules.pullback I.subschemeι).obj M,⊤) := by
  let τ := baseRingToGlobalSections A X (PowerSeries.X : A)
  let D := X.basicOpen τ
  let T := nativeActualGroundSectionsMap k (M.globalSectionsSmul τ)
  obtain ⟨q,hq,hφ⟩ := actual_native_formal_generic_open_coefficients (X := X) k
  let φ : L →+* Γ(X,D) := D.topIso.hom.hom.comp (coefficient q)
  let _ : Module L Γ(M,D) := Module.compHom Γ(M,D) φ
  let _ : Module.Finite A Γ(M,⊤) := actual_native_formal_line_sections_finite
    k hBase I M hM hI hReg x hx hZ
  let _ : Module.IsTorsionFree A Γ(M,⊤) := actual_native_line_global_sections_DVR_torsionFree k M hM hD φ hφ
  let _ : Module.Free A Γ(M,⊤) := inferInstance
  let _ : Module.Finite k Γ((Scheme.Modules.pullback I.subschemeι).obj M,⊤) := hZ
  obtain ⟨e,_⟩ := actual_native_line_generic_sections_fractionBaseChange k M hM hD φ hφ
  obtain ⟨eZ,heZ,_⟩ := actual_native_principal_closed_sections_residue_injection k I M hM τ hI hReg
  have hF : FiniteDimensional L Γ(M,D) := Module.Finite.of_surjective e.toLinearMap e.surjective
  have hG : Module.finrank L Γ(M,D) = Module.finrank A Γ(M,⊤) :=
    e.finrank_eq.symm.trans Module.finrank_baseChange
  let p := (X ↘ Spec (CommRingCat.of A))
  have hC (c : k) (s : Γ(M,⊤)) : PowerSeries.C c • s = c • s := by
    have h : baseRingToGlobalSections A X (PowerSeries.C c) = baseRingToGlobalSections k X c :=
      (RingHom.congr_fun (coefficient_comp p (PowerSeries.C : k →+* A)) c).trans
        (congrArg (fun m : X ⟶ Spec (CommRingCat.of k) => coefficient m c) hBase)
    exact (base_smul_globalSections A X M (PowerSeries.C c) s).trans
      ((congrArg (fun r : Γ(X,⊤) => r • s) h).trans (base_smul_globalSections k X M c s).symm)
  have hX (s : Γ(M,⊤)) : (PowerSeries.X : A) • s = T s :=
    (base_smul_globalSections A X M PowerSeries.X s).trans (globalSectionsSmul_app_top_apply M τ s).symm
  have hQ : Module.finrank k (Γ(M,⊤) ⧸ T.range) = Module.finrank A Γ(M,⊤) :=
    EPI.PowerSeriesFreeResidue.finrank_quotient_X_range_eq T hC hX
  have hLe : Module.finrank k (Γ(M,⊤) ⧸ T.range) ≤ Module.finrank k Γ((Scheme.Modules.pullback I.subschemeι).obj M,⊤) :=
    LinearMap.finrank_le_finrank_of_injective heZ
  exact ⟨q,hq,hF,(hG.trans hQ.symm).le.trans hLe⟩
end
end BiranII.NativeFormalLineGenericRank
