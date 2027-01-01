import BiranIINativeOfficialOrdinaryMarkedMinusOneCancellation
import BiranIINativeOfficialOrdinaryMarkedSignedChart
import BiranIINativeCofinalSiteTensorFrame
import EPIActualNativeFrameTransport
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-! Finite negative-mask normalization on the actual ordinary marked
blowup. The signed class is represented by a genuine line bundle.
Its cohomology in every degree is identified with the actual
nonnegative weighted line, by cancelling one -1 order at a time.
Numerical truncation appears only AFTER the signed geometric
cancellation; the original labels and exceptional ideals never change. -/
namespace BiranII.NativeOfficialOrdinaryMarkedSignedNormalization
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection EPI.ActualNativeFrameTransport
open BiranII.NativeCofinalSiteTensorFrame BiranII.NativeCofinalLineOfficialInvertible
open BiranII.NativeOfficialOrdinaryMarkedSignedChart BiranII.NativeOfficialOrdinaryMarkedMinusOneCancellation
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

set_option maxHeartbeats 1000000 in
theorem actual_cartier_product_nat_class
    {X : Scheme.{u}} {ι : Type w} [Fintype ι]
    (E : ι → X.IdealSheafData) (hE : ∀ i, (E i).IsEffectiveCartier)
    (v : ι → ℕ) :
    mk (TauCeti.isEffectiveCartier_prod (s := Finset.univ)
      (fun i _ => TauCeti.isEffectiveCartier_pow (hE i) (v i))).toInvertibleSheaf =
        ∏ i, mk (hE i).toInvertibleSheaf ^ (v i : ℤ) := by
  classical
  let hP (i : ι) : (E i ^ v i).IsEffectiveCartier :=
    TauCeti.isEffectiveCartier_pow (hE i) (v i)
  let p (i : ι) : LineBundleClass X := mk (hP i).toInvertibleSheaf
  have hClass : ∀ i, p i = mk (hE i).toInvertibleSheaf ^ (v i : ℤ) :=
    fun i => (mk_toInvertibleSheaf_pow (hE i) (v i)).trans
      (zpow_natCast (mk (hE i).toInvertibleSheaf) (v i)).symm
  calc
    _ = ∏ i ∈ (Finset.univ : Finset ι).attach, p i :=
      mk_toInvertibleSheaf_prod (I := fun i => E i ^ v i) Finset.univ (fun i _ => hP i)
    _ = ∏ i, p i := Finset.prod_attach Finset.univ p
    _ = ∏ i, mk (hE i).toInvertibleSheaf ^ (v i : ℤ) :=
      Finset.prod_congr rfl (fun i _ => hClass i)


variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
variable {ι : Type w} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
include π hbase

theorem actual_native_official_ordinary_marked_signed_normalization
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q)
    (n : ι → ℤ) (hn : ∀ i, -1 ≤ n i) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let E (i : ι) := (m i).ker.comap β
    let QB : InvertibleSheaf Y := ⟨Q,actual_native_cofinal_line_isInvertible Q hQ⟩
    let K₀ : Y.IdealSheafData := ∏ i, (m i).ker ^ (n i).toNat
    let H₀ := K₀.comap β
    let L₀ := siteTensor ((Scheme.Modules.pullback β).obj Q) H₀.sheaf
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∃ (hCart : ∀ i, (E i).IsEffectiveCartier) (M : InvertibleSheaf X),
      mk M = LineBundleClass.pullback β (mk QB) *
        (∏ i, mk (hCart i).toInvertibleSheaf ^ n i) ∧
      HasNativeCofinalFrames M.obj ∧
      ∀ d : ℕ, Nonempty (Cohomology M.obj d ≃ₗ[k] Cohomology L₀ d) := by
  classical
  intro I X β E QB K₀ H₀ L₀ overX
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  have hCart (i : ι) : (E i).IsEffectiveCartier := by
    obtain ⟨_A,_alg,_v,_ρ,_coord,_hOpen,_hρ,_hKer,_hEt,_l,_hL,_HC,hC,_hTw,_hClass⟩ :=
      actual_native_official_ordinary_marked_signed_chart π m hbase distinct i
    exact hC i
  let v (i : ι) := (n i).toNat
  have hH : H₀ = ∏ i, E i ^ v i := by
    change (∏ i, (m i).ker ^ v i).comap β = _
    rw [comap_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact comap_pow (m i).ker β (v i)
  have hHProd : (∏ i, E i ^ v i).IsEffectiveCartier :=
    TauCeti.isEffectiveCartier_prod (fun i _ => TauCeti.isEffectiveCartier_pow (hCart i) (v i))
  have hHC : H₀.IsEffectiveCartier := hH.symm ▸ hHProd
  let V := (InvertibleSheaf.pullback β).obj QB
  let L₀B := InvertibleSheaf.tensorProduct V hHC.toInvertibleSheaf
  have hObj : L₀B.obj = L₀ := rfl
  let c (z : ι → ℤ) : LineBundleClass X := LineBundleClass.pullback β (mk QB) *
    (∏ i, mk (hCart i).toInvertibleSheaf ^ z i)
  have hHClass : mk hHC.toInvertibleSheaf =
      ∏ i, mk (hCart i).toInvertibleSheaf ^ (v i : ℤ) :=
    (mk_toInvertibleSheaf_congr hHC hHProd hH).trans (actual_cartier_product_nat_class E hCart v)
  have hBaseClass : mk L₀B = c (fun i => (v i : ℤ)) := by
    change mk (InvertibleSheaf.tensorProduct V hHC.toInvertibleSheaf) = _
    rw [mk_tensorProduct,show mk V = LineBundleClass.pullback β (mk QB) from (pullback_mk β QB).symm,hHClass]
  have hFrameH : HasNativeCofinalFrames H₀.sheaf := by
    apply ideal_hasNativeCofinalFrames H₀
    intro y
    obtain ⟨U,hU,a,ha,hId⟩ := hHC y
    exact ⟨U,hU,a,(Commute.isRegular_iff (fun r => mul_comm a r)).mpr ha,hId⟩
  have hFrameL : HasNativeCofinalFrames L₀ :=
    actual_site_tensor_has_native_cofinal_frames _ _ (pullback_hasNativeCofinalFrames β Q hQ) hFrameH
  let bad : Finset ι := Finset.univ.filter (fun i => n i = -1)
  let wt (s : Finset ι) (i : ι) : ℤ := if i∈s then -1 else (v i : ℤ)
  have hMask : wt bad = n := by
    funext i
    by_cases hi : n i = -1
    · simp [wt,bad,hi]
    · have hNonneg : 0 ≤ n i := by have h := hn i; omega
      have hb : i ∉ bad := fun h => hi (Finset.mem_filter.mp h).2
      exact (ite_eq_right hb).trans (Int.toNat_of_nonneg hNonneg)
  have hClear {s : Finset ι} {j : ι} (hj : j∉s) (hjBad : j∈bad) :
      nativeClearMarkedOrder (wt (insert j s)) j = wt s := by
    funext i
    by_cases hij : i=j
    · subst i
      have h : n j = -1 := (Finset.mem_filter.mp hjBad).2
      simp [nativeClearMarkedOrder,wt,hj,h,v]
    · simp [nativeClearMarkedOrder,wt,hij]
  have norm (s : Finset ι) : s ⊆ bad →
      ∃ M : InvertibleSheaf X, mk M = c (wt s) ∧ HasNativeCofinalFrames M.obj ∧
        ∀ d : ℕ, Nonempty (Cohomology M.obj d ≃ₗ[k] Cohomology L₀ d) := by
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have hw : wt ∅ = fun i => (v i : ℤ) := by funext i; simp [wt]
      refine ⟨L₀B,hw.symm ▸ hBaseClass,hObj.symm ▸ hFrameL,?_⟩
      intro d
      exact ⟨cohomologyBaseLinearEquivOfIso k (eqToIso hObj) d⟩
    | @insert j s hj ih =>
      intro hsub
      have hS : s ⊆ bad := fun i hi => hsub (Finset.mem_insert_of_mem hi)
      have hjBad : j ∈ bad := hsub (Finset.mem_insert_self j s)
      obtain ⟨Mₚ,hMₚ,_hFrₚ,hCompₚ⟩ := ih hS
      have hwj : wt (insert j s) j = -1 := by simp [wt]
      obtain ⟨hCart',M,N,hM,hN,hNObj,hFM,_hFN,hC⟩ :=
        actual_native_official_ordinary_marked_minus_one_cancellation π m hbase distinct j
          Q hQ (wt (insert j s)) hwj
      have hEqCart : hCart' = hCart := Subsingleton.elim _ _
      subst hCart'
      have hM' : mk M = c (wt (insert j s)) := hM
      have hN' : mk N = c (nativeClearMarkedOrder (wt (insert j s)) j) := hN
      rw [hClear hj hjBad] at hN'
      obtain ⟨eNP⟩ := (mk_eq_mk_iff).mp (hN'.trans hMₚ.symm)
      refine ⟨M,hM',hFM,?_⟩
      intro d
      obtain ⟨e,_⟩ := hC d
      obtain ⟨eₚ⟩ := hCompₚ d
      let eN : siteTensor M.obj (E j).sheaf ≅ N.obj := eqToIso hNObj.symm
      exact ⟨e.symm.trans ((cohomologyBaseLinearEquivOfIso k eN d).trans
        ((cohomologyBaseLinearEquivOfIso k eNP d).trans eₚ))⟩
  obtain ⟨M,hM,hFM,hComp⟩ := norm bad (fun _ h => h)
  rw [hMask] at hM
  exact ⟨hCart,M,hM,hFM,hComp⟩

end
end BiranII.NativeOfficialOrdinaryMarkedSignedNormalization
