import BiranIINativeOriginalClusterNearPairGChart
import EPI.SeamBlowCenterSquare
import EPI.SeamSaturationClosure
import EPI.SeamExceptionalWeightEquation
import EPIPaperICobleSecondNativeAllDegreeOneCover
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-! The actual second blowup on the isolated affine pair. This
computes the genuine strict-transform ideal under the canonical
cartesian open map to the official global blowup, not merely a
factorization of scalar equations in an unrelated model. -/
namespace BiranII.NativeClusterOfficialPairStrictProduct
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.Hypersurface (principal pull)
open EPI.Incidence.Coble.Saturation
open BiranII EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
noncomputable section
universe u

private theorem actual_strict_product_on_chart
    {A : Type u} [CommRing A] {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (I D : Y.IdealSheafData) (f : Spec (CommRingCat.of A) ⟶ I.blowup)
    [IsOpenImmersion f] (u y : A)
    (hE : I.comap (f ≫ I.blowupToBase) = principal u)
    (hT : D.comap (f ≫ I.blowupToBase) = principal (u*y))
    (hc : Cancels u y) :
    (D.comap I.blowupToBase).comap f =
      (((I.blowupMap D.subschemeι).ker) * (I.comap I.blowupToBase)).comap f := by
  let β := I.blowupToBase
  let S := (I.blowupMap D.subschemeι).ker
  let E := I.comap β
  have hW : f ⁻¹ᵁ E.support.compl = (principal u).support.compl := by
    rw [← compl_support_comap,← comap_comp,hE]
  have hS : S.comap f = close (D.comap (f ≫ β)) (f ⁻¹ᵁ E.support.compl) :=
    I.comap_ker_blowupMap_subschemeι_eq_map_comap D f
  have hCl : close (principal (u*y)) (principal u).support.compl = principal y := by
    simpa only [pow_one] using (principal_closure hc 1)
  have hS' : S.comap f = principal y := by
    rw [hS,hT,hW]
    exact hCl
  have hEp : E.comap f = principal u := (comap_comp I f β).symm.trans hE
  calc
    (D.comap β).comap f = D.comap (f ≫ β) := (comap_comp D f β).symm
    _ = principal (u*y) := hT
    _ = principal u * principal y := EPI.Incidence.Coble.ExceptionalWeight.product u y
    _ = principal y * principal u := mul_comm _ _
    _ = S.comap f * E.comap f := congrArg₂ (· * ·) hS'.symm hEp.symm
    _ = (S*E).comap f := (comap_mul S E f).symm

private theorem actual_pair_chart_coefficient_read
    {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (I D : Y.IdealSheafData) (w : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion w]
    (J : Ideal A) (r : A) (hI : sheaf J = I.comap w) (hD : D.comap w = principal r)
    (t : actualReesIndex J) :
    let B := actualReesChart J t
    let z := ambientNativeChartArrow J t ≫ place J I w hI
    IsOpenImmersion z ∧
      I.comap (z ≫ I.blowupToBase) = principal (algebraMap A B t.val) ∧
      D.comap (z ≫ I.blowupToBase) = principal (algebraMap A B r) := by
  intro B z
  let a := ambientNativeChartArrow J t
  let q := place J I w hI
  let c : A →+* B := algebraMap A B
  let _ : IsOpenImmersion a := nativeAmbientChart_isOpenImmersion J t
  let _ : IsOpenImmersion q := place_open J I w hI
  have hO : IsOpenImmersion z := IsOpenImmersion.comp a q
  have hC : a ≫ EPI.Incidence.Coble.BlowCenter.contract J = Spec.map (CommRingCat.ofHom c) := by
    unfold EPI.Incidence.Coble.BlowCenter.contract
    rw [TauCeti.AlgebraicGeometry.toSpecCoeff_reesAlgebra]
    exact reesActualChart_awayι_projToBaseSpec J t
  have hz : z ≫ I.blowupToBase = Spec.map (CommRingCat.ofHom c) ≫ w := by
    change (a ≫ q) ≫ I.blowupToBase = _
    rw [Category.assoc,← (square J I w hI).w,← Category.assoc,hC]
    rfl
  have hm : J.map c = Ideal.span ({c t.val} : Set B) :=
    actualReesChart_ideal_principal J t
  let k : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) := Spec.map (CommRingCat.ofHom c)
  have hRead (L : Y.IdealSheafData) :
      L.comap (z ≫ I.blowupToBase) = (L.comap w).comap k :=
    (congrArg (fun f : Spec (CommRingCat.of B) ⟶ Y => L.comap f) hz).trans
      (comap_comp L k w)
  have hE : I.comap (z ≫ I.blowupToBase) = principal (c t.val) :=
    (hRead I).trans ((congrArg (fun L : (Spec (CommRingCat.of A)).IdealSheafData => L.comap k)
      hI.symm).trans ((pull_spec J c).trans (congrArg (fun L : Ideal B => sheaf L) hm)))
  have hT : D.comap (z ≫ I.blowupToBase) = principal (c r) :=
    (hRead D).trans ((congrArg (fun L : (Spec (CommRingCat.of A)).IdealSheafData => L.comap k)
      hD).trans (pull c r))
  exact ⟨hO,hE,hT⟩

private theorem cancels_of_puncture_kernel
    {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)
    (hK : (nativeSecondOldPunctureRingHom I t s).ker =
      Ideal.span ({reesChartRatio I t s} : Set (actualReesChart I t))) :
    Cancels (algebraMap A (actualReesChart I t) t.val) (reesChartRatio I t s) := by
  let B := actualReesChart I t
  let u : B := algebraMap A B t.val
  let y : B := reesChartRatio I t s
  let J : Ideal B := Ideal.span ({algebraMap A B s.val} : Set B)
  let C := B ⧸ J
  let v : C := Ideal.Quotient.mk J u
  let f : B →+* Localization.Away v := nativeSecondOldPunctureRingHom I t s
  have hU : IsUnit (f u) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away v) v
  intro x hx
  have hxJ : u*x ∈ Ideal.span ({y} : Set B) :=
    Ideal.mem_span_singleton.mpr hx
  have hxK : u*x ∈ f.ker := by
    change u*x ∈ (nativeSecondOldPunctureRingHom I t s).ker
    rw [hK]
    exact hxJ
  have hx0 : f u * f x = 0 := (map_mul f _ _).symm.trans (RingHom.mem_ker.mp hxK)
  have hh : x ∈ f.ker := RingHom.mem_ker.mpr (hU.mul_right_eq_zero.mp hx0)
  apply Ideal.mem_span_singleton.mp
  change x ∈ Ideal.span ({y} : Set B)
  rw [← hK]
  exact hh

/- The exact previously checked A relation/ratio proof on the refined
   native pair. Only the kernel part is needed here; it is specialized
   to the new local ring and does not regenerate any rank or product. -/
private theorem refined_pair_puncture_kernel
    {A : Type u} [CommRing A] [IsDomain A] (r g : A)
    (hr : r ≠ 0) (hg : g ≠ 0)
    (hReg : ∀ x : A, g*x ∈ Ideal.span ({r} : Set A) → x ∈ Ideal.span ({r} : Set A)) :
    let J := seamPairIdeal g r
    let tg := seamPairFirstIndex g r hg
    let tr := seamPairSecondIndex g r hr
    (nativeSecondOldPunctureRingHom J tg tr).ker =
      Ideal.span ({reesChartRatio J tg tr} : Set (actualReesChart J tg)) := by
  let J := seamPairIdeal g r
  let tg := seamPairFirstIndex g r hg
  let tr := seamPairSecondIndex g r hr
  let B := actualReesChart J tg
  have hRev : ∀ x : A, r*x ∈ Ideal.span ({g} : Set A) →
      x ∈ Ideal.span ({g} : Set A) :=
    tau_regular_mod_seam r g hr hReg
  let E : (A[X] ⧸ seamRelationIdeal g r) ≃+* B :=
    seamPairQuotientNativeEquiv g r hg hRev
  have hC (x : A) : E (Ideal.Quotient.mk _ (Polynomial.C x)) = algebraMap A B x := by
    let L := Localization.Away g
    let U : Subalgebra A L := seamPairAdjoin g r
    let q : B ≃ₐ[A] U := seamPairChartToAdjoin g r
    apply q.injective
    apply Subtype.ext
    have hc : seamEval g r (Polynomial.C x) = algebraMap A L x :=
      Polynomial.aeval_C _ x
    have hq : q (algebraMap A B x) = algebraMap A U x := q.commutes x
    have hk : (q (algebraMap A B x) : L) = algebraMap A L x :=
      congrArg (fun z : U => (z : L)) hq
    exact (seamPairQuotientNativeEquiv_mk_val g r hg hRev (Polynomial.C x)).trans
      (hc.trans hk.symm)
  have hX : E (Ideal.Quotient.mk _ (Polynomial.X : A[X])) = reesChartRatio J tg tr :=
    seamNativeQuotient_mkX g r hg hr hRev
  obtain ⟨F,hF⟩ := nativeSecondOldRatioQuotient_overCut J tg tr E hC hX
  exact nativeSecondOldPuncture_closureKer J tg tr hReg F hF

/-- Actual two-degree-one cover of the same isolated centre, and
the total-transform = strict-transform times exceptional ideal
identity on its entire genuine preimage in the global blowup. -/
theorem actual_native_cluster_pair_official_strict_total_product
    {A : Type u} [CommRing A] [IsDomain A]
    {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (I D : Y.IdealSheafData) (w : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion w]
    (r g : A) (hr : r ≠ 0) (hg : g ≠ 0)
    (hReg : ∀ x : A, g*x ∈ Ideal.span ({r} : Set A) → x ∈ Ideal.span ({r} : Set A))
    (hI : sheaf (seamPairIdeal g r) = I.comap w)
    (hD : D.comap w = principal r) :
    let J := seamPairIdeal g r
    let q := place J I w hI
    IsOpenImmersion q ∧ Set.range q = I.blowupToBase ⁻¹' Set.range w ∧
      (D.comap I.blowupToBase).comap q =
        (((I.blowupMap D.subschemeι).ker) * (I.comap I.blowupToBase)).comap q := by
  intro J q
  let tg := seamPairFirstIndex g r hg
  let tr := seamPairSecondIndex g r hr
  let ts : Fin 2 → actualReesIndex J := ![tg,tr]
  let a (i : Fin 2) := ambientNativeChartArrow J (ts i)
  let _ : ∀ i : Fin 2, IsOpenImmersion (a i) := fun i => nativeAmbientChart_isOpenImmersion J (ts i)
  have hSpan : Ideal.span (Set.range fun i : Fin 2 => (ts i).val) = J := by
    have hVals : (fun i : Fin 2 => (ts i).val) = ![g,r] := by
      funext i
      fin_cases i <;> rfl
    rw [hVals]
    change Ideal.span (Set.range ![g,r]) = Ideal.span ({g,r} : Set A)
    rw [Matrix.range_cons_cons_empty]
  have hCover : (⨆ i : Fin 2, (a i).opensRange) = ⊤ := by
    change (⨆ i : Fin 2, (ambientNativeChartArrow J (ts i)).opensRange) = ⊤
    simp only [nativeReesDegreeOneChart_opensRange]
    exact TauCeti.AlgebraicGeometry.iSup_basicOpen_monomialDegreeOne hSpan
  have hK : (nativeSecondOldPunctureRingHom J tg tr).ker =
      Ideal.span ({reesChartRatio J tg tr} : Set (actualReesChart J tg)) := refined_pair_puncture_kernel r g hr hg hReg
  refine ⟨place_open J I w hI,place_range J I w hI,?_⟩
  apply ext_of_comap_iSup_opensRange_eq_top a hCover
  intro i
  fin_cases i
  · have h := actual_pair_chart_coefficient_read I D w J r hI hD tg
    let z := ambientNativeChartArrow J tg ≫ q
    let _ : IsOpenImmersion z := h.1
    let B := actualReesChart J tg
    let u : B := algebraMap A B g
    let y : B := reesChartRatio J tg tr
    have hRel : u*y = algebraMap A B r := cobleSecondNativeChart_ratio_relation J tg tr
    have hT : D.comap (z ≫ I.blowupToBase) = principal (u*y) :=
      h.2.2.trans (congrArg principal hRel.symm)
    have hCan : Cancels u y := cancels_of_puncture_kernel J tg tr hK
    have hF := actual_strict_product_on_chart I D z u y h.2.1 hT hCan
    exact (comap_comp (D.comap I.blowupToBase) (ambientNativeChartArrow J tg) q).symm.trans
      (hF.trans (comap_comp (((I.blowupMap D.subschemeι).ker) * (I.comap I.blowupToBase))
        (ambientNativeChartArrow J tg) q))
  · have h := actual_pair_chart_coefficient_read I D w J r hI hD tr
    let z := ambientNativeChartArrow J tr ≫ q
    let _ : IsOpenImmersion z := h.1
    let B := actualReesChart J tr
    let u : B := algebraMap A B r
    have hT : D.comap (z ≫ I.blowupToBase) = principal (u*1) :=
      h.2.2.trans (congrArg principal (mul_one u).symm)
    have hCan : Cancels u (1 : B) := fun x _ => one_dvd x
    have hF := actual_strict_product_on_chart I D z u 1 h.2.1 hT hCan
    exact (comap_comp (D.comap I.blowupToBase) (ambientNativeChartArrow J tr) q).symm.trans
      (hF.trans (comap_comp (((I.blowupMap D.subschemeι).ker) * (I.comap I.blowupToBase))
        (ambientNativeChartArrow J tr) q))

end
end BiranII.NativeClusterOfficialPairStrictProduct
