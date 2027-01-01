import BiranIINativeOfficialOrdinaryMarkedWeightedInclusion
import BiranIINativeWeightedLineKernel
import BiranIINativeLinearKernelCokernelSquare

/-! The actual ordinary marked blowup and the actual closed thick evaluation tuple are
compatible with a specified *value-level* section square. The original geometric weighted
inclusion from the all-weight theorem is used to recover, for EVERY upstairs weighted section,
its actual unweighted pulled section. No abstract kernel/rank identification is assumed. This
rigid native comparison is then used with the fixed original homogeneous Hasse square. -/
namespace BiranII.NativeOfficialOrdinaryMarkedWeightedKernelReadback
open AlgebraicGeometry CategoryTheory Scheme.Modules
open BiranII.NativeOfficialOrdinaryMarkedWeightedInclusion
open BiranII.NativeWeightedLineKernel BiranII.NativeIdealLineMultiplication
open BiranII.NativeLinearKernelCokernelSquare BiranII.NativeClosedLineDiagram
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v w z
variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
variable {ι : Type v} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
include π hbase

theorem actual_native_official_ordinary_marked_weighted_kernel_readback
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q) (n : ι → ℕ)
    {A : Type w} {B : Type z} [AddCommGroup A] [AddCommGroup B] [Module k A] [Module k B] :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let β := I.blowupToBase
    let K : Y.IdealSheafData := ∏ i, (m i).ker ^ n i
    let H := K.comap β
    let Qup := (pullback β).obj Q
    let L := siteTensor Qup H.sheaf
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : I.blowup.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    let T := nativeGroundWeightedTupleEval k Finset.univ (fun i => (m i).ker) n Q
    ∀ (a : A ≃ₗ[k] Γ(Q,⊤))
      (b : (∀ j : (Finset.univ : Finset ι),
        Γ(nativePushPullLine (((m j.val).ker ^ n j.val).subschemeι) Q,⊤)) ≃ₗ[k] B)
      (g : A →ₗ[k] B),
      (∀ c : A, b (T (a c)) = g c) →
        ∃ e : Γ(L,⊤) ≃ₗ[k] LinearMap.ker g,
          ∀ x : Γ(L,⊤), (nativeIdealLineMultiplication H Qup).app ⊤ x =
            ((pullbackPushforwardAdjunction β).unit.app Q).app ⊤ (a (e x).val) := by
  classical
  intro I β K H Qup L overY overX T a b g hB
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : I.blowup.Over (Spec (CommRingCat.of k)) := overX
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
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,rfl⟩ ⟨v,h⟩
    have hu : u = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
    have hv : v = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
    exact hij (distinct (by simpa only [hu,hv] using h.symm))
  obtain ⟨_eD,E,_hD,_hRead,hIncl⟩ :=
    actual_native_official_ordinary_marked_weighted_inclusion_all π m hbase distinct Q hQ n
  obtain ⟨eK,hK⟩ := actual_native_finite_weighted_line_kernel
    k Finset.univ (fun i => (m i).ker) n K rfl hd Q hQ
  have hSq (x : Γ(Q,⊤)) : b (T x) = g (a.symm x) := by
    have h := hB (a.symm x)
    exact (congrArg (fun y : Γ(Q,⊤) => b (T y)) (a.apply_symm_apply x)).symm.trans h
  let eP := nativeLinearKernelEquivOfSquare T g a.symm b hSq
  let e := E.trans (eK.trans eP)
  refine ⟨e,?_⟩
  intro x
  have hv : (e x).val = a.symm ((nativeIdealLineMultiplication K Q).app ⊤ (E x)) :=
    (actual_native_linear_kernel_square T g a.symm b hSq (eK (E x))).trans
      (congrArg a.symm (hK (E x)))
  have ha : a ((e x).val) = (nativeIdealLineMultiplication K Q).app ⊤ (E x) :=
    (congrArg a hv).trans (a.apply_symm_apply _)
  exact (hIncl x).trans (congrArg (fun y : Γ(Q,⊤) =>
    ((pullbackPushforwardAdjunction β).unit.app Q).app ⊤ y) ha.symm)

end
end BiranII.NativeOfficialOrdinaryMarkedWeightedKernelReadback
