import EPIPaperISexticOriginalCobleDVRSecondActualOldAmbientProduct
import EPIPaperISexticOriginalCobleDVRSecondDegreeOneTauRegular

/-! The actual old ambient component ideal on every genuine native
degree-one chart, including the sheared Euler rows. No assumption
that the chosen row is a fixed g-direction or that it is regular
modulo τ is needed. The true Cartier product I_X I_W=(τ) and the
regularity of τ imply the two corresponding literal equations. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII Scheme.IdealSheafData
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev X := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev W := (originalCobleDVRSecondGlobalWToSecond K v).ker
private abbrev C := (originalCobleDVRSecondCentralToGlobal K v).ker
private abbrev B (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) :=
  CommRingCat.of (actualReesChart (J K v U) t)
private abbrev a := originalCobleDVRSecondGlobalDegreeOneArrow K v
private abbrev g (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) : B K v U t :=
  algebraMap Γ(F K v,U.val) (B K v U t) t.val
private abbrev z (U : (F K v).affineOpens) (t tτ : actualReesIndex (J K v U)) : B K v U t :=
  reesChartRatio (J K v U) t tτ
private abbrev τ (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) : B K v U t :=
  originalCobleDVRSecondGlobalDegreeOneCoeff K v U t (PowerSeries.X : PowerSeries K)
private abbrev specIdeal (R : CommRingCat.{u}) (L : Ideal R) : (Spec R).IdealSheafData :=
  ofIdealTop (L.map (Scheme.ΓSpecIso R).inv.hom)

private theorem specIdeal_mul (R : CommRingCat.{u}) (P Q : Ideal R) :
    specIdeal R P * specIdeal R Q = specIdeal R (P*Q) :=
  (ofIdealTop_mul _ _).symm.trans
    (congrArg ofIdealTop (Ideal.map_mul (Scheme.ΓSpecIso R).inv.hom P Q).symm)

private theorem specIdeal_injective (R : CommRingCat.{u}) :
    Function.Injective (specIdeal R) := by
  intro P Q h
  let e := (Scheme.ΓSpecIso R).inv.hom
  have hTop (L : Ideal R) : equivOfIsAffine (specIdeal R L) = L.map e := by
    change equivOfIsAffine (ofIdealTop (L.map e)) = L.map e
    rw [← equivOfIsAffine_symm_apply, OrderRingIso.apply_symm_apply]
  have hMap : P.map e = Q.map e :=
    (hTop P).symm.trans ((congrArg (fun L : (Spec R).IdealSheafData => equivOfIsAffine L) h).trans (hTop Q))
  have he : Function.Bijective e :=
    ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv
  exact (Ideal.comap_map_of_bijective e he (I := P)).symm.trans
    ((congrArg (Ideal.comap e) hMap).trans (Ideal.comap_map_of_bijective e he (I := Q)))

private theorem regular_cancel_principal {R : Type u} [CommRing R] (g : R)
    (hg : IsLeftRegular g) (P Q : Ideal R)
    (h : Ideal.span (Set.singleton g)*P=Ideal.span (Set.singleton g)*Q) : P=Q := by
  apply le_antisymm
  · intro x hx
    have hm : g*x∈Ideal.span (Set.singleton g)*P :=
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self g) hx
    obtain ⟨y,hy,he⟩ := Ideal.mem_span_singleton_mul.mp (h ▸ hm)
    exact hg he ▸ hy
  · intro x hx
    have hm : g*x∈Ideal.span (Set.singleton g)*Q :=
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self g) hx
    obtain ⟨y,hy,he⟩ := Ideal.mem_span_singleton_mul.mp (h.symm ▸ hm)
    exact hg he ▸ hy

theorem original_coble_actual_native_row_tau_regular_product
    (U : (F K v).affineOpens) (t tτ : actualReesIndex (J K v U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K v U) :
    g K v U t * z K v U t tτ=τ K v U t ∧
      IsRegular (g K v U t) ∧ IsRegular (z K v U t tτ) := by
  have hMul : g K v U t * z K v U t tτ=τ K v U t :=
    (cobleSecondNativeChart_ratio_relation (J K v U) t tτ).trans
      (congrArg (algebraMap Γ(F K v,U.val) (B K v U t)) hτ)
  have hT : IsRegular (τ K v U t) :=
    originalCobleDVRSecondNativeDegreeOneCoeff_isRegular K v U t
  have hG : IsRegular (g K v U t) := by
    apply (Commute.isRegular_iff (fun x : B K v U t => mul_comm (g K v U t) x)).mpr
    intro x y h
    apply hT.left
    calc
      τ K v U t*x = z K v U t tτ*(g K v U t*x) := by rw [←hMul]; ac_rfl
      _ = z K v U t tτ*(g K v U t*y) := congrArg (z K v U t tτ * ·) h
      _ = τ K v U t*y := by rw [←hMul]; ac_rfl
  have hZ : IsRegular (z K v U t tτ) := by
    apply (Commute.isRegular_iff (fun x : B K v U t => mul_comm (z K v U t tτ) x)).mpr
    intro x y h
    apply hT.left
    calc
      τ K v U t*x = g K v U t*(z K v U t tτ*x) := by rw [←hMul,mul_assoc]
      _ = g K v U t*(z K v U t tτ*y) := congrArg (g K v U t * ·) h
      _ = τ K v U t*y := by rw [←hMul,mul_assoc]
  exact ⟨hMul,hG,hZ⟩

theorem original_coble_actual_old_ambient_ideal_on_every_native_row
    (U : (F K v).affineOpens) (t tτ : actualReesIndex (J K v U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K v U) :
    (X K v).comap (a K v U t)=specIdeal (B K v U t) (Ideal.span (Set.singleton (z K v U t tτ))) := by
  let R := B K v U t
  let b := a K v U t
  let u := g K v U t
  let w := z K v U t tτ
  let s := τ K v U t
  have hProd : (X K v).comap b * (W K v).comap b=(C K v).comap b :=
    (comap_mul _ _ b).symm.trans
      (congrArg (fun D : (Y K v).IdealSheafData => D.comap b)
        (original_coble_actual_old_and_W_ambient_ideal_product_is_tau K v))
  have hW : (W K v).comap b=specIdeal R (Ideal.span (Set.singleton u)) :=
    originalCobleDVRSecondGlobalW_ideal_on_degreeOne K v U t
  have hC : (C K v).comap b=specIdeal R (Ideal.span (Set.singleton s)) :=
    originalCobleDVRSecondGlobalCentral_ideal_on_degreeOne K v U t
  obtain ⟨L,hL⟩ := exists_ofIdealTop_eq ((X K v).comap b)
  have hP : specIdeal R (Ideal.span (Set.singleton u)*L)=specIdeal R (Ideal.span (Set.singleton s)) :=
    (specIdeal_mul R _ _).symm.trans
      ((congrArg₂ (· * ·) hW.symm hL).trans
        ((mul_comm _ _).trans (hProd.trans hC)))
  have hS : Ideal.span (Set.singleton u)*L=Ideal.span (Set.singleton s) :=
    specIdeal_injective R hP
  have hReg := original_coble_actual_native_row_tau_regular_product K v U t tτ hτ
  have hS' : Ideal.span (Set.singleton u)*L=
      Ideal.span (Set.singleton u)*Ideal.span (Set.singleton w) :=
    hS.trans ((congrArg (fun r : R => Ideal.span (Set.singleton r)) hReg.1.symm).trans
      (Ideal.span_singleton_mul_span_singleton u w).symm)
  exact hL.symm.trans (congrArg (specIdeal R) (regular_cancel_principal u hReg.2.1.left _ _ hS'))

end EPIPaperISexticProj.E0AlgebraicSpecialization
