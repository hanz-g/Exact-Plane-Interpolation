import BiranIIActualOriginalMarkedStagePrimitiveGram

/-! Paper II, Lemma 4.4. Native Euler coefficients for the literal same marked ordinary
point-blowup stage. The primitive intersection form is already known; here the actual Euler
characteristic of the unit, hyperplane pullbacks, and positive exceptional classes and their
inverses supplies the canonical linear term. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
open BiranII.NativeOfficialOrdinaryMarkedSignedEuler

theorem actual_original_marked_stage_chi_canonical_coefficients
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    {ι : Type w} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∀ hCart : ∀ i, ((m i).ker.comap β).IsEffectiveCartier,
      let E (i : ι) : LineBundleClass X := (mk (hCart i).toInvertibleSheaf)⁻¹
      let χX (a : LineBundleClass X) : ℤ := LineBundleClass.eulerCharBelow k a 3
      let χY (b : LineBundleClass Y) : ℤ := LineBundleClass.eulerCharBelow k b 3
      (∀ b : LineBundleClass Y, χX (LineBundleClass.pullback β b) = χY b) ∧
      (∀ i, χX (E i) = χX 1 ∧ χX ((E i)⁻¹) = χX 1 - 1) := by
  classical
  intro I X β overY overX hCart E χX χY
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  have hOff : (I.support.compl : Set ↥Y).Nonempty :=
    actual_original_surface_off_finite_marks_nonempty π m hbase hDistinct
  let A (i : ι) : LineBundleClass X := mk (hCart i).toInvertibleSheaf
  let C (b : LineBundleClass Y) (n : ι → ℤ) : LineBundleClass X :=
    LineBundleClass.pullback β b * ∏ i, A i ^ n i
  have hχ (b : LineBundleClass Y) (n : ι → ℤ) (hn : ∀ i, -1 ≤ n i) :
      2 * χX (C b n) = 2 * χY b - ∑ i, n i * (n i + 1) := by
    obtain ⟨Q,hQ⟩ := LineBundleClass.mk_surjective b
    obtain ⟨hCart',M,hClass,_hFrames,_hFinite,_hHigher,_hEuler,hDouble⟩ :=
      actual_native_official_ordinary_marked_signed_euler π m hbase hDistinct hOff
        Q.obj (EPI.ExtRow.Thickening.frames_line Q) n hn
    have hCartEq : hCart' = hCart := Subsingleton.elim _ _
    subst hCart'
    have hClass' : mk M = LineBundleClass.pullback β (mk Q) * ∏ i, A i ^ n i := hClass
    have hC : mk M = C b n := by
      change mk M = LineBundleClass.pullback β b * ∏ i, A i ^ n i
      rw [← hQ]
      exact hClass'
    have h := hDouble 1
    change 2 * AlgebraicGeometry.Scheme.Modules.eulerCharBelow k X M.obj 3 =
      2 * AlgebraicGeometry.Scheme.Modules.eulerCharBelow k Y Q.obj 3 -
        ∑ i, n i * (n i + 1) at h
    rw [← LineBundleClass.eulerCharBelow_mk k M 3,
      ← LineBundleClass.eulerCharBelow_mk k Q 3,hC,hQ] at h
    exact h
  have hCzero (b : LineBundleClass Y) : C b (fun _ => 0) = LineBundleClass.pullback β b := by
    simp [C]
  have hχP (b : LineBundleClass Y) : χX (LineBundleClass.pullback β b) = χY b := by
    have h := hχ b (fun _ => 0) (fun _ => by norm_num)
    rw [hCzero] at h
    simp only [zero_mul,Finset.sum_const_zero,sub_zero] at h
    omega
  have hχ0 := hχP (1 : LineBundleClass Y)
  rw [LineBundleClass.pullback_one] at hχ0
  let v (i : ι) (t : ℤ) (j : ι) : ℤ := if j=i then t else 0
  have hV (i : ι) (t : ℤ) (ht : -1 ≤ t) : ∀ j, -1 ≤ v i t j := by
    intro j
    by_cases h : j=i
    · simpa [v,h] using ht
    · simp [v,h]
  have hCunit (i : ι) (t : ℤ) : C 1 (v i t) = A i ^ t := by
    change LineBundleClass.pullback β 1 * (∏ j, A j ^ v i t j) = A i ^ t
    rw [LineBundleClass.pullback_one,one_mul,Finset.prod_eq_single i]
    · simp [v]
    · intro j _ h
      simp [v,h]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  have hSum (i : ι) (t : ℤ) :
      (∑ j, v i t j * (v i t j + 1)) = t * (t + 1) := by
    rw [Finset.sum_eq_single i]
    · simp [v]
    · intro j _ h
      simp [v,h]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  refine ⟨hχP,?_⟩
  intro i
  have hP := hχ 1 (v i 1) (hV i 1 (by norm_num))
  have hN := hχ 1 (v i (-1)) (hV i (-1) (by norm_num))
  rw [hCunit,hSum,zpow_one] at hP
  rw [hCunit,hSum,zpow_neg_one] at hN
  change χX ((A i)⁻¹) = χX 1 ∧ χX (((A i)⁻¹)⁻¹) = χX 1 - 1
  rw [inv_inv]
  constructor <;> omega

end
end BiranII.JointOrdinary
