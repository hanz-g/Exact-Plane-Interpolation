import BiranIINativeWeightedLineKernel
import BiranIINativeCofinalLineOfficialInvertible
import BiranIINativeIsoGroundGlobalSections
import EPIActualNativeRegularIdealSiteTensorProductIso
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.BigOperators

/-! Paper II, Lemma 10.4: the actual discrete-convexity step for two disjoint linearly
equivalent effective Cartier fibres. Use the genuine restriction kernels on a single native
line; their common kernel is the actual product-ideal-tensored line. All finiteness is derived
from properness and the native line frames. -/
namespace BiranII.NativeTwoCartierFibreConvexity
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeWeightedLineKernel BiranII.NativeGroundSectionsKernel
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeClosedLineDiagram
open BiranII.NativeClosedIdealLineExact BiranII.NativeIdealLineMultiplication
open BiranII.NativeCofinalLineOfficialInvertible BiranII.NativeIsoGroundGlobalSections
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularIdealProductSameInsertion
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

abbrev nativeFibreRestrictionKernel
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (I : X.IdealSheafData) (M : X.Modules) : Submodule k Γ(M,⊤) :=
  LinearMap.ker (nativeActualGroundSectionsMap k (nativePushPullLineUnit I.subschemeι M))

theorem actual_native_two_disjoint_fibre_line_kernel
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (I J : X.IdealSheafData) (hDisj : Disjoint (I.support : Set ↥X) (J.support : Set ↥X))
    (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    ∃ e : Γ(siteTensor M (I*J).sheaf,⊤) ≃ₗ[k]
      ↥(nativeFibreRestrictionKernel k I M ⊓ nativeFibreRestrictionKernel k J M),
      ∀ z, (e z).val = (nativeIdealLineMultiplication (I*J) M).app ⊤ z := by
  let D : Bool → X.IdealSheafData := fun b => match b with
    | true => I
    | false => J
  let w : Bool → ℕ := fun _ => 1
  let s : Finset Bool := Finset.univ
  have hProd : I*J = ∏ a ∈ s, D a ^ w a := by
    change I*J = ∏ a : Bool, D a ^ w a
    rw [Fintype.prod_bool]
    change I*J = I ^ (1 : ℕ) * J ^ (1 : ℕ)
    simp only [pow_one]
  have hD : Pairwise (fun a b => Disjoint ((D a).support : Set ↥X) ((D b).support : Set ↥X)) := by
    intro a b h
    cases a <;> cases b
    · exact (h rfl).elim
    · exact hDisj.symm
    · exact hDisj
    · exact (h rfl).elim
  obtain ⟨eT,hT⟩ := actual_native_finite_weighted_line_kernel k s D w (I*J) hProd hD M hM
  let T := nativeGroundWeightedTupleEval k s D w M
  let U := nativeFibreRestrictionKernel k I M
  let V := nativeFibreRestrictionKernel k J M
  let zeroOn (K : X.IdealSheafData) (x : Γ(M,⊤)) : Prop :=
    nativeActualGroundSectionsMap k (nativePushPullLineUnit K.subschemeι M) x = 0
  have hPow (K : X.IdealSheafData) (x : Γ(M,⊤)) :
      zeroOn (K^1) x = zeroOn K x :=
    congrArg (fun B : X.IdealSheafData => zeroOn B x) (pow_one K)
  have hKer : LinearMap.ker T = U ⊓ V := by
    apply Submodule.ext
    intro x
    constructor
    · intro hx
      have hz := LinearMap.mem_ker.mp hx
      have hi : zeroOn (I^1) x := congrFun hz (⟨true,Finset.mem_univ true⟩ : s)
      have hj : zeroOn (J^1) x := congrFun hz (⟨false,Finset.mem_univ false⟩ : s)
      exact ⟨LinearMap.mem_ker.mpr (Eq.mp (hPow I x) hi),
        LinearMap.mem_ker.mpr (Eq.mp (hPow J x) hj)⟩
    · rintro ⟨hi,hj⟩
      apply LinearMap.mem_ker.mpr
      funext a
      rcases a with ⟨b,_hb⟩
      cases b
      · exact Eq.mpr (hPow J x) (LinearMap.mem_ker.mp hj)
      · exact Eq.mpr (hPow I x) (LinearMap.mem_ker.mp hi)
  refine ⟨eT.trans (LinearEquiv.ofEq _ _ hKer),?_⟩
  intro z
  exact (LinearEquiv.coe_ofEq_apply hKer (eT z)).trans (hT z)

theorem actual_native_two_equivalent_cartier_fibres_convex
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))]
    (I J : X.IdealSheafData) (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hDisj : Disjoint (I.support : Set ↥X) (J.support : Set ↥X))
    (eF : I.sheaf ≅ J.sheaf) (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    2 * Module.finrank k Γ(siteTensor M I.sheaf,⊤) ≤
      Module.finrank k Γ(M,⊤) + Module.finrank k Γ(siteTensor M (I*I).sheaf,⊤) := by
  let U := nativeFibreRestrictionKernel k I M
  let V := nativeFibreRestrictionKernel k J M
  let _ : M.IsFinitePresentation :=
    (actual_native_cofinal_line_finitePresentation_and_quasicoherent M hM).1
  let _ : Module.Finite k (Cohomology M 0) :=
    AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper k M 0
  let _ : Module.Finite k Γ(M,⊤) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k X M)
  obtain ⟨zI,hSI⟩ := actual_native_closed_ideal_line_shortExact I M hM
  obtain ⟨zJ,hSJ⟩ := actual_native_closed_ideal_line_shortExact J M hM
  let SI := ShortComplex.mk (nativeIdealLineMultiplication I M)
    (nativePushPullLineUnit I.subschemeι M) zI
  let SJ := ShortComplex.mk (nativeIdealLineMultiplication J M)
    (nativePushPullLineUnit J.subschemeι M) zJ
  obtain ⟨eI,_⟩ := actual_native_ground_sections_kernel k SI hSI
  obtain ⟨eJ,_⟩ := actual_native_ground_sections_kernel k SJ hSJ
  let eIJLine : siteTensor M I.sheaf ≅ siteTensor M J.sheaf :=
    TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := M) eF
  have hRankI : Module.finrank k Γ(siteTensor M I.sheaf,⊤) = Module.finrank k ↥U :=
    eI.finrank_eq
  have hRankJ : Module.finrank k Γ(siteTensor M J.sheaf,⊤) = Module.finrank k ↥V :=
    eJ.finrank_eq
  have hIJ : Module.finrank k Γ(siteTensor M I.sheaf,⊤) =
      Module.finrank k Γ(siteTensor M J.sheaf,⊤) :=
    (nativeActualModuleIsoGroundSections k eIJLine).finrank_eq
  have hRegI : RegularPrincipalAroundEveryPoint I := by
    intro x
    obtain ⟨A,hA,a,ha,hEq⟩ := hI x
    exact ⟨A,hA,a,(Commute.isRegular_iff (fun r => mul_comm a r)).mpr ha,hEq⟩
  have hRegJ : RegularPrincipalAroundEveryPoint J := by
    intro x
    obtain ⟨A,hA,a,ha,hEq⟩ := hJ x
    exact ⟨A,hA,a,(Commute.isRegular_iff (fun r => mul_comm a r)).mpr ha,hEq⟩
  obtain ⟨fII,_⟩ := exists_actual_native_regular_ideal_site_tensor_product_iso I I hRegI hRegI
  obtain ⟨fIJ,_⟩ := exists_actual_native_regular_ideal_site_tensor_product_iso I J hRegI hRegJ
  let eProd : (I*I).sheaf ≅ (I*J).sheaf :=
    fII.symm ≪≫ TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := I.sheaf) eF ≪≫ fIJ
  let eProdLine : siteTensor M (I*I).sheaf ≅ siteTensor M (I*J).sheaf :=
    TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := M) eProd
  obtain ⟨eBoth,_⟩ := actual_native_two_disjoint_fibre_line_kernel k I J hDisj M hM
  have hRankBoth : Module.finrank k Γ(siteTensor M (I*I).sheaf,⊤) =
      Module.finrank k ↥(U ⊓ V) :=
    ((nativeActualModuleIsoGroundSections k eProdLine).trans eBoth).finrank_eq
  have hDim : Module.finrank k ↥(U ⊔ V) + Module.finrank k ↥(U ⊓ V) =
      Module.finrank k ↥U + Module.finrank k ↥V :=
    Submodule.finrank_sup_add_finrank_inf_eq U V
  have hBound : Module.finrank k ↥(U ⊔ V) ≤ Module.finrank k Γ(M,⊤) :=
    Submodule.finrank_le (U ⊔ V)
  omega

end
end BiranII.NativeTwoCartierFibreConvexity
