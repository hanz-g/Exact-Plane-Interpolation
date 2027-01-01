import BiranIINativeOfficialOrdinaryMarkedSignedSections
import BiranIINativeOfficialOrdinaryMarkedWeightedSections
import BiranIINativeWeightedLineKernel

/-! Actual H⁰ of any signed representative on the original ordinary
marked blowup is the kernel of the genuine finite thick marked
evaluation on the SAME base line Q. The order -1 disappears only
after the already checked geometric exceptional cancellation.
The comparison reads the kernel inclusion by the actual native ideal
multiplication, not by a separate dimension or matrix calculation. -/
namespace BiranII.NativeOfficialOrdinaryMarkedSignedKernel
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeCofinalLineOfficialInvertible
open BiranII.NativeOfficialOrdinaryMarkedSignedSections
open BiranII.NativeOfficialOrdinaryMarkedWeightedSections
open BiranII.NativeWeightedLineKernel
open BiranII.NativeIdealLineMultiplication BiranII.NativeClosedLineDiagram
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
variable {ι : Type w} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
include π hbase

theorem actual_native_official_ordinary_marked_signed_kernel
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q)
    (n : ι → ℤ) (hn : ∀ i, -1 ≤ n i) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let QB : InvertibleSheaf Y := ⟨Q,actual_native_cofinal_line_isInvertible Q hQ⟩
    let v (i : ι) := (n i).toNat
    let K : Y.IdealSheafData := ∏ i, (m i).ker ^ v i
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    let T := nativeGroundWeightedTupleEval k Finset.univ (fun i => (m i).ker) v Q
    ∃ hCart : ∀ i, ((m i).ker.comap β).IsEffectiveCartier,
      let C := LineBundleClass.pullback β (mk QB) *
        (∏ i, mk (hCart i).toInvertibleSheaf ^ n i)
      (∃ M : InvertibleSheaf X, mk M = C ∧ HasNativeCofinalFrames M.obj) ∧
      ∀ (N : InvertibleSheaf X), mk N = C →
        ∃ E : Γ(N.obj,⊤) ≃ₗ[k] Γ(siteTensor Q K.sheaf,⊤),
          ∃ e : Γ(N.obj,⊤) ≃ₗ[k] LinearMap.ker T,
            ∀ x, (e x).val = (nativeIdealLineMultiplication K Q).app ⊤ (E x) := by
  classical
  intro I X β QB v K overY overX T
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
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
  have hDisj : Pairwise (fun i j => Disjoint ((m i).ker.support : Set ↥Y)
      ((m j).ker.support : Set ↥Y)) := by
    intro i j hij
    rw [hSupport i,hSupport j]
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,h⟩
    have ha : a = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
    have hb : b = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
    exact hij (distinct (by simpa only [ha,hb] using h.symm))
  obtain ⟨hCart,hRep,hSection⟩ :=
    actual_native_official_ordinary_marked_signed_sections π m hbase distinct Q hQ n hn
  obtain ⟨eWeighted⟩ :=
    (actual_native_official_ordinary_marked_weighted_sections_all π m hbase distinct Q hQ v).1
  obtain ⟨eKernel,hKernel⟩ := actual_native_finite_weighted_line_kernel
    k Finset.univ (fun i => (m i).ker) v K rfl hDisj Q hQ
  refine ⟨hCart,hRep,?_⟩
  intro N hN
  obtain ⟨eN⟩ := hSection N hN
  let E := eN.trans eWeighted
  exact ⟨E,E.trans eKernel,fun x => hKernel (E x)⟩

end
end BiranII.NativeOfficialOrdinaryMarkedSignedKernel
