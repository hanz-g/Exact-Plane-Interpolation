import BiranIINativeOfficialOrdinaryMarkedMinusOneRestriction
import BiranIINativeClosedLineSourceIso
import BiranIINativeClosedImmersionCohomology
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct

/-! Actual all-degree cancellation of a shifted exceptional order -1.
A genuine representative of the literal signed marked class has actual
zero cohomology on the same original exceptional fibre. Tensor with its
own effective Cartier ideal, changing only order -1 to 0. The genuine
native ideal inclusion induces the indicated cohomology equivalence in
every degree, including H0; no higher vanishing assumption. -/
namespace BiranII.NativeOfficialOrdinaryMarkedMinusOneCancellation
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeClosedIdealLineExact BiranII.NativeClosedLineDiagram
open BiranII.NativeIdealLineMultiplication BiranII.NativeClosedLineSourceIso
open BiranII.NativeClosedImmersionCohomology
open BiranII.NativeOfficialOrdinaryMarkedMinusOneRestriction
open BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

private theorem native_cofinal_of_actual_invertible
    {X : Scheme.{u}} (M : X.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M) :
    HasNativeCofinalFrames M := by
  obtain ⟨ι,W,hW,e⟩ := (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover
      (X := X) (M := M)).mp hM
  intro U x hx
  have hmem : x ∈ ⨆ i, W i := hW.iSup_eq_top.ge (Opens.mem_top x)
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hmem
  obtain ⟨eᵢ⟩ := e i
  exact ⟨W i ⊓ U,inf_le_right,⟨hi,hx⟩,⟨restrictNativeFrame M (homOfLE inf_le_left) eᵢ⟩⟩

/-- This internal exact row consumes the actual closed fibre vanishing
proved by the geometric theorem below, including its zeroth degree.
The equivalence is the map induced by the literal ideal multiplication. -/
private theorem native_closed_line_actual_zero_all_degree
    (k : Type u) [Field k] {X R : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    (r : R ⟶ X) [IsClosedImmersion r] (J : X.IdealSheafData) (hJ : r.ker = J)
    (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (hZero : ∀ q : ℕ, Subsingleton (Cohomology ((Scheme.Modules.pullback r).obj M) q)) :
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
    ∀ d : ℕ, ∃ e : Cohomology (siteTensor M J.sheaf) d ≃ₗ[k] Cohomology M d,
      ∀ x, e x = cohomologyMapBaseLinear k X (nativeIdealLineMultiplication J M) d x := by
  intro overX d
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let _ : R.Over (Spec (CommRingCat.of k)) := ⟨r ≫ rX⟩
  let _ : r.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let j : J.subscheme ⟶ X := J.subschemeι
  have hk : r.ker = j.ker := hJ.trans J.ker_subschemeι.symm
  let t : R ⟶ J.subscheme := IsClosedImmersion.lift j r hk.ge
  have ht : t ≫ j = r := IsClosedImmersion.lift_fac j r hk.ge
  let _ : IsIso t := IsClosedImmersion.isIso_of_ker_eq r j t ht hk
  let eQ : nativePushPullLine j M ≅ nativePushPullLine r M :=
    nativeClosedLineIsoOfSourceIso (asIso t) j M ≪≫
      eqToIso (congrArg (fun f : R ⟶ X => nativePushPullLine f M) ht)
  obtain ⟨hz,hS⟩ := actual_native_closed_ideal_line_shortExact J M hM
  let S := ShortComplex.mk (nativeIdealLineMultiplication J M)
    (nativePushPullLineUnit J.subschemeι M) hz
  have hS₀ : S.ShortExact := hS
  have hQ (q : ℕ) : Subsingleton (Cohomology S.X₃ q) := by
    let e := (cohomologyBaseLinearEquivOfIso k eQ q).trans
      (nativeCohomologyPushforwardBaseLinearEquiv r k ((Scheme.Modules.pullback r).obj M) q)
    exact ⟨fun x y => e.injective ((hZero q).elim _ _)⟩
  let f := cohomologyMapBaseLinear k X S.f d
  have hf : Function.Bijective f := by
    cases d with
    | zero =>
      let _ : Mono S.f := hS₀.mono_f
      have hBij : Function.Bijective (cohomologyMap S.f 0) :=
        ⟨cohomologyMap_injective S.f,
          fun y => (exact_cohomologyMap_cohomologyMap hS₀ 0 y).mp ((hQ 0).elim _ _)⟩
      simpa only [f,coe_cohomologyMapBaseLinear] using hBij
    | succ a =>
      simpa only [f,coe_cohomologyMapBaseLinear] using
        (cohomologyMap_f_bijective hS₀ a (a+1) rfl (hQ a) (hQ (a+1)))
  exact ⟨LinearEquiv.ofBijective f hf,fun x => rfl⟩


/-- Change just the original label j to order zero. -/
def nativeClearMarkedOrder {ι : Type w} (n : ι → ℤ) (j : ι) : ι → ℤ :=
  let _ : DecidableEq ι := Classical.decEq ι
  fun i => if i=j then 0 else n i

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
variable {ι : Type w} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
include π hbase

theorem actual_native_official_ordinary_marked_minus_one_cancellation
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) (j : ι)
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q)
    (n : ι → ℤ) (hn : n j = -1) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let E (i : ι) := (m i).ker.comap β
    let QB : InvertibleSheaf Y := ⟨Q,actual_native_cofinal_line_isInvertible Q hQ⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∃ (hCart : ∀ i, (E i).IsEffectiveCartier) (M N : InvertibleSheaf X),
      mk M = LineBundleClass.pullback β (mk QB) *
        (∏ i, mk (hCart i).toInvertibleSheaf ^ n i) ∧
      mk N = LineBundleClass.pullback β (mk QB) *
        (∏ i, mk (hCart i).toInvertibleSheaf ^ (nativeClearMarkedOrder n j i)) ∧
      N.obj = siteTensor M.obj (E j).sheaf ∧
      HasNativeCofinalFrames M.obj ∧ HasNativeCofinalFrames N.obj ∧
      ∀ d : ℕ,
        ∃ e : Cohomology (siteTensor M.obj (E j).sheaf) d ≃ₗ[k] Cohomology M.obj d,
          ∀ x, e x = cohomologyMapBaseLinear k X
            (nativeIdealLineMultiplication (E j) M.obj) d x := by
  classical
  intro I X β E QB overX
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  obtain ⟨hCart,M,R,r,_r₀,hMClass,_hPB,hClosed,hKer,hZero⟩ :=
    actual_native_official_ordinary_marked_minus_one_restriction π m hbase distinct j Q hQ n hn
  let _ : IsClosedImmersion r := hClosed
  let b (i : ι) := mk (hCart i).toInvertibleSheaf
  let N := InvertibleSheaf.tensorProduct M (hCart j).toInvertibleSheaf
  have hSingle : (∏ i, if i=j then b j else 1) = b j := by
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro i _ hi
      simp [hi]
  have hProd : (∏ i, b i ^ n i) * b j = ∏ i, b i ^ (nativeClearMarkedOrder n j i) := by
    rw [← hSingle,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i=j
    · subst i
      simp [nativeClearMarkedOrder,hn]
    · simp [nativeClearMarkedOrder,hi]
  have hN : mk N = LineBundleClass.pullback β (mk QB) *
      (∏ i, b i ^ (nativeClearMarkedOrder n j i)) := by
    rw [show mk N = mk M * b j from mk_tensorProduct M (hCart j).toInvertibleSheaf,hMClass]
    change (LineBundleClass.pullback β (mk QB) * (∏ i, b i ^ n i)) * b j = _
    rw [mul_assoc,hProd]
  have hFM : HasNativeCofinalFrames M.obj := native_cofinal_of_actual_invertible M.obj M.property
  have hFN : HasNativeCofinalFrames N.obj := native_cofinal_of_actual_invertible N.obj N.property
  exact ⟨hCart,M,N,hMClass,hN,rfl,hFM,hFN,
    native_closed_line_actual_zero_all_degree k (β ≫ π) r (E j) hKer M.obj hFM hZero⟩

end
end BiranII.NativeOfficialOrdinaryMarkedMinusOneCancellation
