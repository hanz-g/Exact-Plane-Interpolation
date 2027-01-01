import BiranIINativeOfficialOrdinaryMarkedSignedNormalization

/-! The signed class normalization on the SAME actual ordinary marked
blowup, now at the genuine global section space. It compares EVERY
representative of the exact signed Picard class, not only the witness
chosen by the mask proof. Thus a line already chosen in the signed
Euler argument (and the actual q:14 moving line) can be compared
without reselecting its first-stage line or its marked surface. -/
namespace BiranII.NativeOfficialOrdinaryMarkedSignedSections
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeCofinalLineOfficialInvertible
open BiranII.NativeOfficialOrdinaryMarkedSignedNormalization
open BiranII.NativeCofinalSiteTensorFrame
open BiranII.NativeOfficialOrdinaryMarkedSignedChart
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
variable {ι : Type w} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
include π hbase

theorem actual_native_official_ordinary_marked_signed_sections
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q)
    (n : ι → ℤ) (hn : ∀ i, -1 ≤ n i) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let QB : InvertibleSheaf Y := ⟨Q,actual_native_cofinal_line_isInvertible Q hQ⟩
    let K₀ : Y.IdealSheafData := ∏ i, (m i).ker ^ (n i).toNat
    let L₀ := siteTensor ((Scheme.Modules.pullback β).obj Q) (K₀.comap β).sheaf
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∃ (hCart : ∀ i, ((m i).ker.comap β).IsEffectiveCartier),
      let c := LineBundleClass.pullback β (mk QB) *
        (∏ i, mk (hCart i).toInvertibleSheaf ^ n i)
      (∃ M : InvertibleSheaf X, mk M = c ∧ HasNativeCofinalFrames M.obj) ∧
      ∀ M : InvertibleSheaf X, mk M = c →
        Nonempty (Γ(M.obj,⊤) ≃ₗ[k] Γ(L₀,⊤)) := by
  intro I X β QB K₀ L₀ overX
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  obtain ⟨hCart,M₀,hM,hFr,hEquiv⟩ :=
    actual_native_official_ordinary_marked_signed_normalization π m hbase distinct Q hQ n hn
  refine ⟨hCart,⟨M₀,hM,hFr⟩,?_⟩
  intro M hClass
  obtain ⟨e⟩ := (mk_eq_mk_iff).mp (hClass.trans hM.symm)
  obtain ⟨e₀⟩ := hEquiv 0
  let E : Cohomology M.obj 0 ≃ₗ[k] Cohomology L₀ 0 :=
    (cohomologyBaseLinearEquivOfIso k e 0).trans e₀
  exact ⟨(cohomologyZeroBaseLinearEquiv k X M.obj).symm.trans
    (E.trans (cohomologyZeroBaseLinearEquiv k X L₀))⟩

/-- The literal canonical nonnegative weighted line has the original
Picard product class. The cofinal frame is the ACTUAL one already
available on the original first stage; it is not reconstructed here. -/
theorem actual_native_official_ordinary_marked_nonnegative_class
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q)
    (v : ι → ℕ) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let QB : InvertibleSheaf Y := ⟨Q,actual_native_cofinal_line_isInvertible Q hQ⟩
    let K : Y.IdealSheafData := ∏ i, (m i).ker ^ v i
    let H := K.comap β
    let L := siteTensor ((Scheme.Modules.pullback β).obj Q) H.sheaf
    ∀ hFrame : HasNativeCofinalFrames L,
      ∃ hCart : ∀ i, ((m i).ker.comap β).IsEffectiveCartier,
        mk (⟨L,actual_native_cofinal_line_isInvertible L hFrame⟩ : InvertibleSheaf X) =
          LineBundleClass.pullback β (mk QB) *
            (∏ i, mk (hCart i).toInvertibleSheaf ^ (v i : ℤ)) := by
  intro I X β QB K H L hFrame
  have hn (i : ι) : -1 ≤ (v i : ℤ) := by omega
  obtain ⟨hCart,_M,_hM,_hFr,_hEq⟩ :=
    actual_native_official_ordinary_marked_signed_normalization π m hbase distinct Q hQ
      (fun i => (v i : ℤ)) hn
  let E (i : ι) := (m i).ker.comap β
  have hH : H = ∏ i, E i ^ v i := by
    change (∏ i, (m i).ker ^ v i).comap β = _
    rw [comap_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact comap_pow (m i).ker β (v i)
  have hProd : (∏ i, E i ^ v i).IsEffectiveCartier :=
    TauCeti.isEffectiveCartier_prod (fun i _ => TauCeti.isEffectiveCartier_pow (hCart i) (v i))
  have hHC : H.IsEffectiveCartier := hH.symm ▸ hProd
  let V := (InvertibleSheaf.pullback β).obj QB
  let LCan : InvertibleSheaf X := ⟨L,actual_native_cofinal_line_isInvertible L hFrame⟩
  have hCan : LCan = InvertibleSheaf.tensorProduct V hHC.toInvertibleSheaf := rfl
  have hClass : mk hHC.toInvertibleSheaf = ∏ i, mk (hCart i).toInvertibleSheaf ^ (v i : ℤ) :=
    (mk_toInvertibleSheaf_congr hHC hProd hH).trans
      (BiranII.NativeOfficialOrdinaryMarkedSignedNormalization.actual_cartier_product_nat_class E hCart v)
  refine ⟨hCart,?_⟩
  change mk LCan = _
  rw [hCan,mk_tensorProduct,show mk V = LineBundleClass.pullback β (mk QB) from
    (pullback_mk β QB).symm,hClass]

end
end BiranII.NativeOfficialOrdinaryMarkedSignedSections
