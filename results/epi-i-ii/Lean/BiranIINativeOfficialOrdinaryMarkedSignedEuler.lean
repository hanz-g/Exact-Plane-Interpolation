import BiranIINativeOfficialOrdinaryMarkedSignedNormalization
import BiranIINativeOfficialOrdinaryMarkedWeightedEuler
import BiranIIAdjacent

/-! The actual signed Euler formula on one ordinary marked stage,
all shifted weights at least -1. The actual signed module is normalized
by the already proved finite geometric mask, then compared by the
actual weighted direct image/jet length. The doubled formula writes
the exact signed Riemann–Roch decrement without integer division. -/
namespace BiranII.NativeOfficialOrdinaryMarkedSignedEuler
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeCofinalLineOfficialInvertible
open BiranII.NativeOfficialOrdinaryMarkedSignedNormalization
open BiranII.NativeOfficialOrdinaryMarkedWeightedEuler
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem signed_jet_length_double {ι : Type w} [Fintype ι]
    (n : ι → ℤ) (hn : ∀ i, -1 ≤ n i) :
    2 * (BiranII.jetLength (fun i => (n i).toNat) : ℤ) =
      ∑ i, n i * (n i + 1) := by
  have h (i : ι) : 2 * (BiranII.tri (n i).toNat : ℤ) = n i * (n i+1) := by
    by_cases he : n i = -1
    · simp [he,BiranII.tri]
    · have hpos : 0 ≤ n i := by have h' := hn i; omega
      have htri : 2 * (BiranII.tri (n i).toNat : ℤ) =
          ((n i).toNat : ℤ)*(((n i).toNat : ℤ)+1) := by
        exact_mod_cast BiranII.tri_double (n i).toNat
      rw [Int.toNat_of_nonneg hpos] at htri
      exact htri
  simp only [BiranII.jetLength,Nat.cast_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => h i)


variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
variable {ι : Type w} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
include π hbase

theorem actual_native_official_ordinary_marked_signed_euler
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (hNe : (((⨅ i, (m i).ker : Y.IdealSheafData).support.compl) : Set ↥Y).Nonempty)
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q)
    (n : ι → ℤ) (hn : ∀ i, -1 ≤ n i) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let QB : InvertibleSheaf Y := ⟨Q,actual_native_cofinal_line_isInvertible Q hQ⟩
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∃ (hCart : ∀ i, ((m i).ker.comap β).IsEffectiveCartier) (M : InvertibleSheaf X),
      mk M = LineBundleClass.pullback β (mk QB) *
        (∏ i, mk (hCart i).toInvertibleSheaf ^ n i) ∧
      HasNativeCofinalFrames M.obj ∧
      (∀ d : ℕ, Module.Finite k (Cohomology M.obj d)) ∧
      (∀ d : ℕ, Nonempty (Cohomology M.obj (d+2) ≃ₗ[k] Cohomology Q (d+2))) ∧
      (∀ N : ℕ, eulerCharBelow k X M.obj (N+2) =
        eulerCharBelow k Y Q (N+2) - (BiranII.jetLength (fun i => (n i).toNat) : ℤ)) ∧
      ∀ N : ℕ, 2 * eulerCharBelow k X M.obj (N+2) =
        2 * eulerCharBelow k Y Q (N+2) - ∑ i, n i * (n i+1) := by
  classical
  intro I X β QB overY overX
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let v (i : ι) := (n i).toNat
  let K₀ : Y.IdealSheafData := ∏ i, (m i).ker ^ v i
  let L₀ := siteTensor ((Scheme.Modules.pullback β).obj Q) (K₀.comap β).sheaf
  obtain ⟨hCart,M,hClass,hFM,hComp⟩ :=
    actual_native_official_ordinary_marked_signed_normalization π m hbase distinct Q hQ n hn
  obtain ⟨_hFL,hFinL,hHigherL,hEulerL⟩ :=
    actual_native_official_ordinary_marked_weighted_euler π m hbase distinct hNe Q hQ v
  let e (d : ℕ) : Cohomology M.obj d ≃ₗ[k] Cohomology L₀ d := Classical.choice (hComp d)
  have hFinM (d : ℕ) : Module.Finite k (Cohomology M.obj d) := by
    let _ : Module.Finite k (Cohomology L₀ d) := hFinL d
    exact Module.Finite.equiv (e d).symm
  have hEulerComp (N : ℕ) : eulerCharBelow k X M.obj (N+2) = eulerCharBelow k X L₀ (N+2) := by
    simp only [eulerCharBelow_def]
    exact Finset.sum_congr rfl (fun d _ =>
      congrArg (fun z : ℕ => (-1 : ℤ)^d * (z : ℤ)) (e d).finrank_eq)
  have hEuler (N : ℕ) : eulerCharBelow k X M.obj (N+2) =
      eulerCharBelow k Y Q (N+2) - (BiranII.jetLength v : ℤ) :=
    (hEulerComp N).trans (hEulerL N)
  refine ⟨hCart,M,hClass,hFM,hFinM,?_,hEuler,?_⟩
  · intro d
    obtain ⟨eHigher⟩ := hHigherL d
    exact ⟨(e (d+2)).trans eHigher⟩
  · intro N
    have hLen := signed_jet_length_double n hn
    have hE := hEuler N
    change eulerCharBelow k X M.obj (N+2) =
      eulerCharBelow k Y Q (N+2) - (BiranII.jetLength (fun i => (n i).toNat) : ℤ) at hE
    omega

end
end BiranII.NativeOfficialOrdinaryMarkedSignedEuler
