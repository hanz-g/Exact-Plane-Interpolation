import BiranIIActualOriginalMarkedStagePicardGeneration
import BiranIINativeOfficialOrdinaryMarkedSignedEuler
import EPIThickeningCentralDivisor
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic

/-! II, Proposition 4.3. The actual marked stage of a fixed point blowup
has the genuine primitive intersection matrix on the original scheme.
The native signed Euler formula at nonnegative weights computes the four
Euler characteristics defining the original Chow pairing. The marked
positive exceptional classes are exactly the inverses of the actual
exceptional ideal classes, not numerical replacements. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

open BiranII.NativeOfficialOrdinaryMarkedSignedEuler

theorem actual_original_marked_stage_primitive_gram
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    {ι : Type w} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let _ : X.Over (Spec (.of k)) := ⟨β ≫ π⟩
    ∃ hCart : ∀ i, ((m i).ker.comap β).IsEffectiveCartier,
      let E (i : ι) : LineBundleClass X := (mk (hCart i).toInvertibleSheaf)⁻¹
      (∀ b c : LineBundleClass Y,
        classIntersectionNumber k X (LineBundleClass.pullback β b) (LineBundleClass.pullback β c) =
          classIntersectionNumber k Y b c) ∧
      (∀ (b : LineBundleClass Y) (i : ι),
        classIntersectionNumber k X (LineBundleClass.pullback β b) (E i) = 0) ∧
      (∀ i, classIntersectionNumber k X (E i) (E i) = -1) ∧
      (∀ i j, i ≠ j → classIntersectionNumber k X (E i) (E j) = 0) := by
  classical
  intro I X β overY overX
  let _ : Y.Over (Spec (.of k)) := overY
  let _ : X.Over (Spec (.of k)) := overX
  have hOff : (I.support.compl : Set ↥Y).Nonempty :=
    actual_original_surface_off_finite_marks_nonempty π m hbase hDistinct
  obtain ⟨hCart,_hGen⟩ := actual_original_marked_stage_picard_generation π m hbase hDistinct
  let A (i : ι) : LineBundleClass X := mk (hCart i).toInvertibleSheaf
  let C (b : LineBundleClass Y) (n : ι → ℤ) : LineBundleClass X :=
    LineBundleClass.pullback β b * ∏ i, A i ^ n i
  let χX (a : LineBundleClass X) : ℤ := LineBundleClass.eulerCharBelow k a 3
  let χY (b : LineBundleClass Y) : ℤ := LineBundleClass.eulerCharBelow k b 3
  have hχ (b : LineBundleClass Y) (n : ι → ℤ) (hn : ∀ i, 0 ≤ n i) :
      2 * χX (C b n) = 2 * χY b - ∑ i, n i * (n i + 1) := by
    obtain ⟨Q,hQ⟩ := LineBundleClass.mk_surjective b
    have hN (i : ι) : -1 ≤ n i := by
      have hi := hn i
      omega
    obtain ⟨hCart',M,hClass,_hFrames,_hFinite,_hHigher,_hEuler,hDouble⟩ :=
      actual_native_official_ordinary_marked_signed_euler π m hbase hDistinct hOff
        Q.obj (EPI.ExtRow.Thickening.frames_line Q) n hN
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
    have h := hχ b (fun _ => 0) (fun _ => le_rfl)
    rw [hCzero] at h
    simp only [zero_mul,Finset.sum_const_zero,sub_zero] at h
    omega
  have hCadd (b c : LineBundleClass Y) (n n' : ι → ℤ) :
      C (b*c) (fun i => n i+n' i) = C b n * C c n' := by
    simp only [C,LineBundleClass.pullback_mul,zpow_add,Finset.prod_mul_distrib]
    ac_rfl
  have hWeight (n n' : ι → ℤ) :
      (∑ i, (n i+n' i)*(n i+n' i+1)) =
        (∑ i, n i*(n i+1)) + (∑ i, n' i*(n' i+1)) + 2*(∑ i, n i*n' i) := by
    calc
      _ = ∑ i, (n i*(n i+1) + n' i*(n' i+1) + 2*(n i*n' i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.mul_sum]
  -- All inverse class pairings needed by the primitive matrix use only
  -- the actual Euler comparisons with nonnegative exceptional weights.
  have hPair (b c : LineBundleClass Y) (n n' : ι → ℤ)
      (hn : ∀ i, 0 ≤ n i) (hn' : ∀ i, 0 ≤ n' i) :
      classIntersectionNumber k X (C b n)⁻¹ (C c n')⁻¹ =
        classIntersectionNumber k Y b⁻¹ c⁻¹ - ∑ i, n i*n' i := by
    have h0 := hχP (1 : LineBundleClass Y)
    rw [LineBundleClass.pullback_one] at h0
    have h1 := hχ b n hn
    have h2 := hχ c n' hn'
    have hSum := hχ (b*c) (fun i => n i+n' i) (fun i => add_nonneg (hn i) (hn' i))
    rw [hCadd,hWeight] at hSum
    simp only [classIntersectionNumber_eq,inv_inv]
    change χX 1 - χX (C b n) - χX (C c n') + χX (C b n * C c n') =
      χY 1 - χY b - χY c + χY (b*c) - ∑ i, n i*n' i
    omega
  let v (i j : ι) : ℤ := if j=i then 1 else 0
  have hv (i j : ι) : 0 ≤ v i j := by
    by_cases h : j=i <;> simp [v,h]
  have hCunit (i : ι) : C 1 (v i) = A i := by
    change LineBundleClass.pullback β 1 * (∏ j, A j ^ v i j) = A i
    rw [LineBundleClass.pullback_one,one_mul,Finset.prod_eq_single i]
    · simp [v]
    · intro j _ h
      simp [v,h]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  have hDot (i j : ι) : (∑ l, v i l*v j l) = v j i := by
    rw [Finset.sum_eq_single i]
    · simp [v]
    · intro l _ h
      simp [v,h]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  have hEE (i j : ι) :
      classIntersectionNumber k X (A i)⁻¹ (A j)⁻¹ = -(∑ l, v i l*v j l) := by
    have h := hPair 1 1 (v i) (v j) (hv i) (hv j)
    simpa only [hCunit,inv_one,classIntersectionNumber_one_left,zero_sub] using h
  refine ⟨hCart,?_⟩
  intro E
  refine ⟨?_,?_,?_,?_⟩
  · intro b c
    exact classIntersectionNumber_pullback_of_eulerCharBelow β hχP b c
  · intro b i
    change classIntersectionNumber k X (LineBundleClass.pullback β b) (A i)⁻¹ = 0
    have h := hPair b⁻¹ 1 (fun _ => 0) (v i) (fun _ => le_rfl) (hv i)
    simpa only [hCzero,hCunit,LineBundleClass.pullback_inv,inv_inv,inv_one,
      classIntersectionNumber_one_right,zero_mul,Finset.sum_const_zero,sub_zero] using h
  · intro i
    change classIntersectionNumber k X (A i)⁻¹ (A i)⁻¹ = -1
    rw [hEE,hDot]
    simp [v]
  · intro i j h
    change classIntersectionNumber k X (A i)⁻¹ (A j)⁻¹ = 0
    rw [hEE,hDot]
    simp [v,h]

end
end BiranII.JointOrdinary
