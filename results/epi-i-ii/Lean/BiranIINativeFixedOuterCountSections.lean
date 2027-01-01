import BiranIINativeFixedOldAttachingLayerKernel
import BiranIINativeWeightedLineKernel

/-! The geometric outer count in the original corner formula is the
ordinary Γ of the actual old line with the indicated closed attaching
curves subtracted. The target coefficient coordinates disappear by
the true restriction-kernel comparison; this consumes the already
verified weighted closed evaluation row. -/
namespace BiranII.NativeFixedOuterCountSections
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeAttachingBinaryProjectiveFractions BiranII.NativeCentralFixedOuterLayerMap
open BiranII.NativeFixedOldAttachingLayerKernel BiranII.NativeWeightedLineKernel
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection LinearMap Module
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v
variable (k : Type u) [Field k] [Infinite k]
local notation "GL" => (attachingGrading k)

theorem actual_native_fixed_outer_count_sections
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {ι : Type v} [DecidableEq ι] (R : ι → Scheme.{u})
    [∀ i, (R i).Over (Spec (CommRingCat.of k))]
    (r : ∀ i, R i ⟶ X) [∀ i, (r i).IsOver (Spec (CommRingCat.of k))]
    (M : X.Modules) [Module.Finite k Γ(M,⊤)] (hM : HasNativeCofinalFrames M)
    (d : ι → ℕ) (w : ∀ i, R i ≅ Proj GL)
    (hW : ∀ i, (w i).hom ≫ Proj.toSpecCoeff (R := k) GL = (R i ↘ Spec (CommRingCat.of k)))
    (e : ∀ i, (pullback (r i)).obj M ≅ (pullback (w i).hom).obj
      (Proj.twistingSheaf GL (d i : ℤ)))
    (J : ι → X.IdealSheafData) (a : ∀ i, R i ≅ (J i).subscheme)
    (ha : ∀ i, (a i).hom ≫ (J i).subschemeι = r i)
    (hD : Pairwise (fun i j => Disjoint ((J i).support : Set ↥X) ((J j).support : Set ↥X)))
    (S : Finset ι) :
    let q (i : ι) := nativeFixedOldAttachingLayerMap k (r i) M (d i) (w i) (hW i) (e i)
    outerCount q S =
      (Module.finrank k Γ(siteTensor M (∏ i ∈ S, J i).sheaf,⊤) : ℤ) := by
  classical
  intro q
  let K : X.IdealSheafData := ∏ i ∈ S, J i
  let t := nativeGroundWeightedTupleEval k S J (fun _ => 1) M
  obtain ⟨E,_hE⟩ := actual_native_finite_weighted_line_kernel k S J (fun _ => 1) K
    (by simp only [K,pow_one]) hD M hM
  have hZ (x : Γ(M,⊤)) (i : ι) :
      q i x = 0 ↔ nativeActualGroundSectionsMap k (nativePushPullLineUnit (J i).subschemeι M) x = 0 :=
    actual_native_fixed_old_attaching_layer_map_zero_iff k (r i) M (d i) (w i)
      (hW i) (e i) (J i) (a i) (ha i) x
  have hK : ker t = zerosOn q S := by
    ext x
    have hM' : x ∈ zerosOn q S ↔ ∀ i ∈ S, q i x = 0 := by
      change x ∈ common (fun i => ker (q i)) S ↔ _
      rw [mem_common]
      simp only [LinearMap.mem_ker]
    rw [LinearMap.mem_ker,hM']
    let P (I : X.IdealSheafData) : Prop :=
      nativeActualGroundSectionsMap k (nativePushPullLineUnit I.subschemeι M) x = 0
    constructor
    · intro hx i hi
      have h : P (J i ^ (1 : ℕ)) := congrFun hx ⟨i,hi⟩
      exact (hZ x i).mpr ((congrArg P (pow_one (J i))).mp h)
    · intro hx
      funext i
      change P (J i.val ^ (1 : ℕ))
      exact (congrArg P (pow_one (J i.val)).symm).mp ((hZ x i.val).mp (hx i.val i.property))
  have hFin : Module.finrank k Γ(siteTensor M K.sheaf,⊤) =
      Module.finrank k (zerosOn q S) := E.finrank_eq.trans (congrArg (fun A : Submodule k Γ(M,⊤) =>
        Module.finrank k A) hK)
  exact congrArg (fun n : ℕ => (n : ℤ)) hFin.symm

end
end BiranII.NativeFixedOuterCountSections
