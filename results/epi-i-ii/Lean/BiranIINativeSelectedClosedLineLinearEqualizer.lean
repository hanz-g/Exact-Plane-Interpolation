import BiranIISelectedClosedLineEqualizerCore
import BiranIINativePushforwardGlobalSectionsCokernel
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.Pi

/-! Linearize the actual selected closed-union equalizer, over the same
chosen k and the exact actual closed component restriction arrows. The
actual section's two components are the literal adjunction units, not
an isomorphic replacement chosen solely from cardinality. -/
namespace BiranII.NativeSelectedClosedLineLinearEqualizer
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open BiranII.SelectedClosedLineEqualizerCore BiranII.NativeClosedLineDiagram
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

variable (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable {ι : Type v}

abbrev nativeClosedGlobalLine (I : X.IdealSheafData) (M : X.Modules) :=
  Γ(nativePushPullLine I.subschemeι M,⊤)

def nativeSelectedClosedLineDifference (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (M : X.Modules) :
    (nativeClosedGlobalLine I M × (∀ i, nativeClosedGlobalLine (J i) M)) →ₗ[k]
      (∀ i, nativeClosedGlobalLine (I ⊔ J i) M) :=
  LinearMap.pi fun i =>
    (nativeActualGroundSectionsMap k (actualClosedLineRestriction
      (show I ≤ I ⊔ J i from le_sup_left) M)).comp
      (LinearMap.fst k (nativeClosedGlobalLine I M) (∀ i, nativeClosedGlobalLine (J i) M)) -
    (nativeActualGroundSectionsMap k (actualClosedLineRestriction
      (show J i ≤ I ⊔ J i from le_sup_right) M)).comp
      ((LinearMap.proj i : (∀ j, nativeClosedGlobalLine (J j) M) →ₗ[k]
        nativeClosedGlobalLine (J i) M).comp
        (LinearMap.snd k (nativeClosedGlobalLine I M) (∀ j, nativeClosedGlobalLine (J j) M)))

theorem actual_native_selected_closed_line_linear_equalizer
    (I : X.IdealSheafData) (J : ι → X.IdealSheafData) (M : X.Modules)
    (hEq : SelectedClosedLineEqualizer I J M) :
    ∃ e : Γ(M,⊤) ≃ₗ[k] LinearMap.ker (nativeSelectedClosedLineDifference k I J M),
      ∀ s : Γ(M,⊤),
        (e s).val.1 = (nativePushPullLineUnit I.subschemeι M).app ⊤ s ∧
        ∀ i, (e s).val.2 i = (nativePushPullLineUnit (J i).subschemeι M).app ⊤ s := by
  let D := nativeSelectedClosedLineDifference k I J M
  let A := nativeClosedGlobalLine I M
  let B := ∀ i, nativeClosedGlobalLine (J i) M
  let f : Γ(M,⊤) →ₗ[k] A × B :=
    (nativeActualGroundSectionsMap k (nativePushPullLineUnit I.subschemeι M)).prod
      (LinearMap.pi fun i => nativeActualGroundSectionsMap k (nativePushPullLineUnit (J i).subschemeι M))
  have hf (s : Γ(M,⊤)) : D (f s) = 0 := by
    funext i
    let hI : I ≤ I ⊔ J i := le_sup_left
    let hJ : J i ≤ I ⊔ J i := le_sup_right
    change (actualClosedLineRestriction hI M).app ⊤ ((nativePushPullLineUnit I.subschemeι M).app ⊤ s) -
      (actualClosedLineRestriction hJ M).app ⊤ ((nativePushPullLineUnit (J i).subschemeι M).app ⊤ s) = 0
    have hA := congrArg (fun h : M ⟶ nativePushPullLine (I ⊔ J i).subschemeι M => h.app ⊤ s)
      (actualClosedLineRestriction_unit hI M)
    have hB := congrArg (fun h : M ⟶ nativePushPullLine (I ⊔ J i).subschemeι M => h.app ⊤ s)
      (actualClosedLineRestriction_unit hJ M)
    exact sub_eq_zero.mpr (hA.trans hB.symm)
  have hCompat (z : A × B) (hz : D z = 0) : ∀ i,
      (actualClosedLineRestriction (show I ≤ I ⊔ J i from le_sup_left) M).app ⊤ z.1 =
      (actualClosedLineRestriction (show J i ≤ I ⊔ J i from le_sup_right) M).app ⊤ (z.2 i) := by
    intro i
    have h := congrFun hz i
    change (actualClosedLineRestriction (show I ≤ I ⊔ J i from le_sup_left) M).app ⊤ z.1 -
      (actualClosedLineRestriction (show J i ≤ I ⊔ J i from le_sup_right) M).app ⊤ (z.2 i) = 0 at h
    exact sub_eq_zero.mp h
  let F : Γ(M,⊤) →ₗ[k] LinearMap.ker D := f.codRestrict _ (fun s => LinearMap.mem_ker.mpr (hf s))
  have hF : Function.Bijective F := by
    constructor
    · intro s t hst
      have h : f s = f t := congrArg Subtype.val hst
      obtain ⟨q,_hq,hu⟩ := (hEq (f s).1 (f s).2).mp (hCompat (f s) (hf s))
      have hs : (nativePushPullLineUnit I.subschemeι M).app ⊤ s = (f s).1 ∧
          ∀ i, (nativePushPullLineUnit (J i).subschemeι M).app ⊤ s = (f s).2 i :=
        ⟨rfl,fun i => rfl⟩
      have ht : (nativePushPullLineUnit I.subschemeι M).app ⊤ t = (f s).1 ∧
          ∀ i, (nativePushPullLineUnit (J i).subschemeι M).app ⊤ t = (f s).2 i :=
        ⟨congrArg (fun z : A × B => z.1) h.symm,
          fun i => congrArg (fun z : A × B => z.2 i) h.symm⟩
      exact (hu s hs).trans (hu t ht).symm
    · intro z
      obtain ⟨s,hs,_⟩ := (hEq z.val.1 z.val.2).mp (hCompat z.val (LinearMap.mem_ker.mp z.property))
      exact ⟨s,Subtype.ext (Prod.ext hs.1 (funext hs.2))⟩
  exact ⟨LinearEquiv.ofBijective F hF,fun s => ⟨rfl,fun i => rfl⟩⟩

end
end BiranII.NativeSelectedClosedLineLinearEqualizer
