import BiranIINativeOfficialOrdinaryMarkedWeightedAllDegree
import BiranIIOriginalMarkedWeightedJetSectionsFinite
import BiranIINativeWeightedTupleLineFlasque
import BiranIINativeFiniteClosedMarkedBaseHigherCohomology
import BiranIINativeCofinalLineOfficialInvertible
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic

/-! The actual Euler decrement on the original ordinary marked OFFICIAL
blowup, for every nonnegative weight roster, with an arbitrary signed
actual base line. No numerical RR is assumed. Use the exact native
all-degree weighted direct-image comparison and the genuine marked
fat Γ length. The official short-exact Euler formula applies because
the actual thick target is flasque, so even if H^2 of the line is
nonzero the boundary at every cutoff ≥2 vanishes. -/
namespace BiranII.NativeOfficialOrdinaryMarkedWeightedEuler
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeOfficialOrdinaryMarkedWeightedSections
open BiranII.NativeOfficialOrdinaryMarkedWeightedAllDegree
open BiranII.OriginalSurfaceMarkedCoordinateRoster BiranII.OriginalMarkedWeightedJetSectionsFinite
open BiranII.NativeCofinalLineOfficialInvertible
open BiranII.NativeClosedIdealLineExact BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeMarkedThickLineFlasque BiranII.NativeWeightedTupleLineFlasque
open BiranII.NativeFiniteClosedMarkedBaseHigherCohomology
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
variable {ι : Type w} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
include π hbase

theorem actual_native_official_ordinary_marked_weighted_euler
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (hNe : (((⨅ i, (m i).ker : Y.IdealSheafData).support.compl) : Set ↥Y).Nonempty)
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let β := I.blowupToBase
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : I.blowup.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∀ n : ι → ℕ,
      let K : Y.IdealSheafData := ∏ i, (m i).ker ^ n i
      let L := siteTensor ((Scheme.Modules.pullback β).obj Q) (K.comap β).sheaf
      HasNativeCofinalFrames L ∧
      (∀ d : ℕ, Module.Finite k (Cohomology L d)) ∧
      (∀ d : ℕ, Nonempty (Cohomology L (d+2) ≃ₗ[k] Cohomology Q (d+2))) ∧
      ∀ N : ℕ, eulerCharBelow k I.blowup L (N+2) =
        eulerCharBelow k Y Q (N+2) - (BiranII.jetLength n : ℤ) := by
  classical
  intro I β overY overX n K L
  let X := I.blowup
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let _ : IsSeparated π := inferInstance
  let _ : IsProper (Y ↘ Spec (CommRingCat.of k)) := inferInstanceAs (IsProper π)
  let _ : Q.IsFinitePresentation :=
    (actual_native_cofinal_line_finitePresentation_and_quasicoherent Q hQ).1
  have hFinQ (d : ℕ) : Module.Finite k (Cohomology Q d) :=
    AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper k Q d
  obtain ⟨hL,hComp⟩ :=
    actual_native_official_ordinary_marked_weighted_all_degree π m hbase distinct hNe Q hQ n
  obtain ⟨hP,_hStr,_hMap,_eImg⟩ :=
    actual_native_official_ordinary_marked_weighted_image_all π m hbase distinct n
  let _ : IsProper β := hP
  let _ : IsProper (X ↘ Spec (CommRingCat.of k)) := inferInstanceAs (IsProper (β ≫ π))
  let _ : L.IsFinitePresentation :=
    (actual_native_cofinal_line_finitePresentation_and_quasicoherent L hL).1
  have hFinL (d : ℕ) : Module.Finite k (Cohomology L d) :=
    AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper k L d
  let B := siteTensor Q K.sheaf
  let e (d : ℕ) : Cohomology L d ≃ₗ[k] Cohomology B d := Classical.choice (hComp d)
  have hFinB (d : ℕ) : Module.Finite k (Cohomology B d) := by
    let _ : Module.Finite k (Cohomology L d) := hFinL d
    exact Module.Finite.equiv (e d)
  obtain ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEt,_hKer⟩ :=
    actual_original_surface_marked_pruned_coordinate_roster π m hbase distinct
  let _ : ∀ i, Algebra k (A i) := alg
  let _ : ∀ i, IsOpenImmersion (v i) := hOpen
  let _ : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hClosed (i : ι) : IsClosedImmersion (m i) :=
    isClosedImmersion_of_comp_eq_id π (m i) (hbase i)
  let _ : ∀ i, IsClosedImmersion (m i) := hClosed
  let _ : ∀ i, QuasiCompact (m i) := fun i => by
    constructor
    intro U _ _
    exact (Set.toFinite ((m i) ⁻¹' U : Set (PrimeSpectrum k))).isCompact
  have hSupport (i : ι) : ((m i).ker.support : Set ↥Y) = Set.range (m i) := by
    rw [Scheme.Hom.support_ker,(m i).isClosedEmbedding.isClosed_range.closure_eq]
  have hd : Pairwise (fun i j => Disjoint ((m i).ker.support : Set ↥Y)
      ((m j).ker.support : Set ↥Y)) := by
    intro i j hij
    rw [hSupport i,hSupport j]
    exact (avoid i j hij.symm).mono_left (owns i)
  obtain ⟨_hJet,hLen⟩ :=
    actual_original_marked_weighted_jet_sections_exact_length π m hbase
      (fun i => (A i : Type u)) v hv avoid owns coord hEt n Q hQ
  obtain ⟨hz,hS⟩ := actual_native_closed_ideal_line_shortExact K Q hQ
  let S := ShortComplex.mk (nativeIdealLineMultiplication K Q)
    (nativePushPullLineUnit K.subschemeι Q) hz
  have hS₀ : S.ShortExact := hS
  have hF : S.X₃.presheaf.IsFlasque :=
    actual_native_weighted_tuple_line_isFlasque Finset.univ (fun i => (m i).ker) n K rfl hd Q hQ
      (fun i => actual_native_marked_thick_line_isFlasque (m i.val) (n i.val) Q)
  let _ : TopCat.Presheaf.IsFlasque ((SheafOfModules.toSheaf Y.ringCatSheaf).obj S.X₃).obj := hF
  have hHigherFat (d : ℕ) : Subsingleton (Cohomology S.X₃ (d+1)) :=
    TauCeti.Topology.subsingleton_H_succ_of_isFlasque (X := Y.toTopCat)
      ((SheafOfModules.toSheaf Y.ringCatSheaf).obj S.X₃) d
  have hC0 : Module.finrank k (Cohomology S.X₃ 0) = BiranII.jetLength n :=
    (cohomologyZeroBaseLinearEquiv k Y S.X₃).finrank_eq.trans hLen
  have hFatEuler (N : ℕ) : eulerCharBelow k Y S.X₃ (N+1) = (BiranII.jetLength n : ℤ) := by
    induction N with
    | zero =>
        rw [eulerCharBelow_succ,eulerCharBelow_zero,pow_zero,one_mul,zero_add,
          hC0]
    | succ N ih =>
        let _ : Subsingleton (Cohomology S.X₃ (N+1)) := hHigherFat N
        rw [eulerCharBelow_succ,ih,
          Module.finrank_zero_of_subsingleton (M := Cohomology S.X₃ (N+1)),
          Nat.cast_zero,mul_zero,add_zero]
  have hEulerComp (r : ℕ) : eulerCharBelow k X L r = eulerCharBelow k Y B r := by
    simp only [eulerCharBelow_def]
    exact Finset.sum_congr rfl (fun d _ =>
      congrArg (fun z : ℕ => (-1 : ℤ)^d * (z : ℤ)) (e d).finrank_eq)
  refine ⟨hL,hFinL,?_,?_⟩
  · intro d
    obtain ⟨eHigher,_hHigher⟩ := actual_native_finite_closed_marked_base_higher_cohomology
      π Finset.univ m hClosed hd n K rfl Q hQ d
    exact ⟨(e (d+2)).trans eHigher⟩
  · intro N
    let _ : Subsingleton (Cohomology S.X₃ (N+1)) := hHigherFat N
    let δ := cohomologyδBaseLinear k Y hS₀ (N+1) (N+2) rfl
    have hδ : δ = 0 := by
      apply LinearMap.ext
      intro x
      exact (congrArg δ (Subsingleton.elim x 0)).trans (map_zero δ)
    have hAdd := eulerCharBelow_eq_add_of_cohomologyδ_eq_zero k hS₀ (N+1)
      (fun d _ _ => hFinB d) (fun d _ => hFinQ d) hδ
    have hFat := hFatEuler (N+1)
    change eulerCharBelow k Y Q (N+2) =
      eulerCharBelow k Y B (N+2) + eulerCharBelow k Y S.X₃ (N+2) at hAdd
    change eulerCharBelow k Y S.X₃ (N+2) = (BiranII.jetLength n : ℤ) at hFat
    rw [hEulerComp]
    omega

end
end BiranII.NativeOfficialOrdinaryMarkedWeightedEuler
