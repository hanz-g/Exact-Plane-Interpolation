import BiranIINativeOfficialOrdinaryMarkedSignedEuler

/-! Two successive signed twists. The second construction uses the signed line M1 and the second
set of marks on the first blowup. The plane case supplies the initial Euler characteristic and
higher vanishing. -/
namespace BiranII.NativeTwoStageMarkedSignedEuler
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.ActualOpenDualFrame
open BiranII.NativeCofinalLineOfficialInvertible
open BiranII.NativeOfficialOrdinaryMarkedSignedEuler
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z

variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
variable {ι : Type w} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
include π hbase

theorem actual_native_two_stage_marked_signed_euler
    (hDistinct₁ : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (hNe₁ : (((⨅ i, (m i).ker : Y.IdealSheafData).support.compl) : Set ↥Y).Nonempty)
    {ρ : Type z} [Fintype ρ]
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (⨅ i, (m i).ker : Y.IdealSheafData).blowup))
    (hq : ∀ b, q b ≫ ((⨅ i, (m i).ker : Y.IdealSheafData).blowupToBase ≫ π) =
      𝟙 (Spec (CommRingCat.of k)))
    (hDistinct₂ : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k)))
    (hNe₂ : (((⨅ b, (q b).ker :
      (⨅ i, (m i).ker : Y.IdealSheafData).blowup.IdealSheafData).support.compl) :
      Set ↥((⨅ i, (m i).ker : Y.IdealSheafData).blowup)).Nonempty)
    (hInt₁ : IsIntegral (⨅ i, (m i).ker : Y.IdealSheafData).blowup)
    (hProper₁ : IsProper ((⨅ i, (m i).ker : Y.IdealSheafData).blowupToBase ≫ π))
    (hSmooth₁ : SmoothOfRelativeDimension 2
      ((⨅ i, (m i).ker : Y.IdealSheafData).blowupToBase ≫ π))
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q)
    (nV : ι → ℤ) (hnV : ∀ j, -1 ≤ nV j)
    (nH : ρ → ℤ) (hnH : ∀ b, -1 ≤ nH b)
    (χ₀ : ℤ)
    (hBaseEuler : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩;
      ∀ N : ℕ, eulerCharBelow k Y Q (N+2) = χ₀)
    (hBaseHigh : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩;
      ∀ d : ℕ, Subsingleton (Cohomology Q (d+2))) :
    let I₁ : Y.IdealSheafData := ⨅ i, (m i).ker
    let X₁ := I₁.blowup
    let β₁ := I₁.blowupToBase
    let I₂ : X₁.IdealSheafData := ⨅ b, (q b).ker
    let X₂ := I₂.blowup
    let β₂ := I₂.blowupToBase
    let QB : InvertibleSheaf Y := ⟨Q,actual_native_cofinal_line_isInvertible Q hQ⟩
    let _ : X₁.Over (Spec (CommRingCat.of k)) := ⟨β₁ ≫ π⟩
    let _ : X₂.Over (Spec (CommRingCat.of k)) := ⟨β₂ ≫ (β₁ ≫ π)⟩
    ∃ (hCart₁ : ∀ i, ((m i).ker.comap β₁).IsEffectiveCartier) (M₁ : InvertibleSheaf X₁)
      (hCart₂ : ∀ b, ((q b).ker.comap β₂).IsEffectiveCartier) (M₂ : InvertibleSheaf X₂),
      mk M₁ = LineBundleClass.pullback β₁ (mk QB) *
        (∏ i, mk (hCart₁ i).toInvertibleSheaf ^ nV i) ∧
      mk M₂ = LineBundleClass.pullback β₂ (mk M₁) *
        (∏ b, mk (hCart₂ b).toInvertibleSheaf ^ nH b) ∧
      HasNativeCofinalFrames M₁.obj ∧ HasNativeCofinalFrames M₂.obj ∧
      (∀ j : ℕ, Module.Finite k (Cohomology M₁.obj j)) ∧
      (∀ j : ℕ, Module.Finite k (Cohomology M₂.obj j)) ∧
      (∀ j : ℕ, Subsingleton (Cohomology M₁.obj (j+2))) ∧
      (∀ j : ℕ, Subsingleton (Cohomology M₂.obj (j+2))) ∧
      (∀ N : ℕ, 2 * eulerCharBelow k X₁ M₁.obj (N+2) =
        2 * χ₀ - ∑ i, nV i * (nV i+1)) ∧
      ∀ N : ℕ, 2 * eulerCharBelow k X₂ M₂.obj (N+2) =
        2 * χ₀ - (∑ i, nV i * (nV i+1)) - ∑ b, nH b * (nH b+1) := by
  classical
  intro I₁ X₁ β₁ I₂ X₂ β₂ QB over₁ over₂
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : X₁.Over (Spec (CommRingCat.of k)) := over₁
  let _ : X₂.Over (Spec (CommRingCat.of k)) := over₂
  let π₁ := β₁ ≫ π
  let _ : IsIntegral X₁ := hInt₁
  let _ : IsProper π₁ := hProper₁
  let _ : SmoothOfRelativeDimension 2 π₁ := hSmooth₁
  obtain ⟨hCart₁,M₁,hClass₁,hFrame₁,hFin₁,hHigh₁,_hE₁,hDouble₁⟩ :=
    actual_native_official_ordinary_marked_signed_euler π m hbase hDistinct₁ hNe₁ Q hQ nV hnV
  obtain ⟨hCart₂,M₂,hClass₂,hFrame₂,hFin₂,hHigh₂,_hE₂,hDouble₂⟩ :=
    actual_native_official_ordinary_marked_signed_euler π₁ q hq hDistinct₂ hNe₂
      M₁.obj hFrame₁ nH hnH
  have hZero₁ (j : ℕ) : Subsingleton (Cohomology M₁.obj (j+2)) := by
    obtain ⟨e⟩ := hHigh₁ j
    exact e.toEquiv.subsingleton_congr.mpr (hBaseHigh j)
  have hZero₂ (j : ℕ) : Subsingleton (Cohomology M₂.obj (j+2)) := by
    obtain ⟨e⟩ := hHigh₂ j
    exact e.toEquiv.subsingleton_congr.mpr (hZero₁ j)
  have hEuler₁ (N : ℕ) : 2 * eulerCharBelow k X₁ M₁.obj (N+2) =
      2 * χ₀ - ∑ i, nV i * (nV i+1) := by
    have ht := hDouble₁ N
    change 2 * eulerCharBelow k X₁ M₁.obj (N+2) =
      2 * eulerCharBelow k Y Q (N+2) - ∑ i, nV i * (nV i+1) at ht
    exact ht.trans (congrArg (fun x : ℤ => 2*x - ∑ i, nV i * (nV i+1)) (hBaseEuler N))
  refine ⟨hCart₁,M₁,hCart₂,M₂,hClass₁,hClass₂,hFrame₁,hFrame₂,hFin₁,hFin₂,
    hZero₁,hZero₂,hEuler₁,?_⟩
  intro N
  have ht := hDouble₂ N
  change 2 * eulerCharBelow k X₂ M₂.obj (N+2) =
    2 * eulerCharBelow k X₁ M₁.obj (N+2) - ∑ b, nH b * (nH b+1) at ht
  exact ht.trans (congrArg (fun x : ℤ => x - ∑ b, nH b * (nH b+1)) (hEuler₁ N))

end
end BiranII.NativeTwoStageMarkedSignedEuler
