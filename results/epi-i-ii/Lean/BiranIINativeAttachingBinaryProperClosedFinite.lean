import BiranIINativeAffineLineProperClosedFinite
import BiranIINativeAttachingBinaryProjectiveFractions
import BiranIINativeStandardProjectivePlaneIntegral
import BiranIIOriginalLabelledProjectiveSpace
import EPIPaperICobleStandardBinaryProjPolynomialChart
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The actual retained-label attaching projective line has finite
proper closed sets consisting of closed points. Use the already strict
ordinary binary polynomial chart theorem and the canonical label
reindexing from the very same retained labels. This establishes the
topology of the literal original attaching curve, over any field. -/
namespace BiranII.NativeAttachingBinaryProperClosedFinite
open AlgebraicGeometry CategoryTheory TopologicalSpace Topology HomogeneousLocalization
open BiranII.NativeAttachingBinaryProjectiveFractions
open BiranII.NativeStandardProjectivePlaneIntegral
open BiranII.OriginalLabelledProjectiveSpace
open BiranII.NativeAffineLineProperClosedFinite
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

private def retainedBinaryLabelsEquiv : Fin 2 ≃ AttachingLabels :=
  Equiv.ofBijective (fun i : Fin 2 => (⟨some i, by simp⟩ : AttachingLabels)) ⟨
    fun _ _ h => Option.some.inj (congrArg Subtype.val h), by
      rintro ⟨i,hi⟩
      cases i with
      | none => exact (hi rfl).elim
      | some j => exact ⟨j,Subtype.ext rfl⟩⟩

theorem actual_native_attaching_binary_proper_closed_finite_closed_points
    (k : Type u) [Field k]
    (C : Set ↥(Proj (attachingGrading k)))
    (hC : IsClosed C) (hProper : C ≠ Set.univ) :
    C.Finite ∧ ∀ x ∈ C, IsClosed ({x} : Set ↥(Proj (attachingGrading k))) := by
  classical
  let P := Proj (attachingGrading k)
  let G := MvPolynomial.homogeneousSubmodule (Fin 2) k
  let Q := Proj G
  let _ : IsIntegral P := actual_native_labelled_coordinate_line_integral (k := k)
  let e : P ≅ Q := labelledProjectiveIso k retainedBinaryLabelsEquiv.symm
  let H : ↥P ≃ₜ ↥Q := Scheme.homeoOfIso e
  let E (i : Fin 2) : standardBinaryChartRing k i ≃+* k[X] :=
    Classical.choose (standardBinaryChart_polynomial k i)
  let Hc (i : Fin 2) :
      PrimeSpectrum k[X] ≃ₜ PrimeSpectrum (standardBinaryChartRing k i) :=
    (PrimeSpectrum.homeomorphOfRingEquiv (E i)).symm
  let j (i : Fin 2) : Spec (CommRingCat.of (standardBinaryChartRing k i)) ⟶ Q :=
    Proj.awayι G (MvPolynomial.X i) (MvPolynomial.X_mem_homogeneousSubmodule i) Nat.one_pos
  let f (i : Fin 2) : PrimeSpectrum k[X] → ↥P :=
    fun p => H.symm (j i (Hc i p))
  have hfOpen (i : Fin 2) : IsOpenEmbedding (f i) :=
    H.symm.isOpenEmbedding.comp ((j i).isOpenEmbedding.comp (Hc i).isOpenEmbedding)
  have hSup : (⨆ i : Fin 2, Proj.basicOpen G (MvPolynomial.X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin 2) k).le
  have hCover (z : P) : ∃ i : Fin 2, z ∈ Set.range (f i) := by
    have hz : H z ∈ (⨆ i : Fin 2, Proj.basicOpen G (MvPolynomial.X i)) := by
      rw [hSup]
      exact Set.mem_univ _
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    have hi' : H z ∈ (j i).opensRange := by
      simpa only [j,Proj.opensRange_awayι] using hi
    obtain ⟨q,hq⟩ := hi'
    obtain ⟨p,hp⟩ := (Hc i).surjective q
    refine ⟨i,p,?_⟩
    change H.symm (j i (Hc i p)) = z
    exact (congrArg H.symm ((congrArg (j i) hp).trans hq)).trans (H.symm_apply_apply z)
  have hLocalProper (i : Fin 2) : (f i ⁻¹' C) ≠ Set.univ := by
    intro he
    have hη : genericPoint P ∈ Set.range (f i) := by
      apply ((genericPoint_spec P).mem_open_set_iff (hfOpen i).isOpen_range).mpr
      let p : PrimeSpectrum k[X] := ⟨⊥,inferInstance⟩
      exact ⟨f i p,Set.mem_univ _,⟨p,rfl⟩⟩
    obtain ⟨p,hp⟩ := hη
    have hpc : p ∈ f i ⁻¹' C := by
      rw [he]
      exact Set.mem_univ _
    have hpC : f i p ∈ C := hpc
    have hηC : genericPoint P ∈ C := hp ▸ hpC
    exact hProper (Set.Subset.antisymm (Set.subset_univ _)
      (((genericPoint_spec P).mem_closed_set_iff hC).mp hηC))
  have hLocal (i : Fin 2) : (f i ⁻¹' C).Finite ∧
      ∀ x ∈ f i ⁻¹' C, IsClosed ({x} : Set (PrimeSpectrum k[X])) :=
    actual_native_affine_line_proper_closed_finite_closed_points k _ (hC.preimage (hfOpen i).continuous)
      (hLocalProper i)
  have hFin : (⋃ i : Fin 2, f i '' (f i ⁻¹' C)).Finite :=
    Set.finite_iUnion fun i => (hLocal i).1.image (f i)
  refine ⟨hFin.subset ?_,?_⟩
  · intro x hx
    obtain ⟨i,p,hp⟩ := hCover x
    refine Set.mem_iUnion.mpr ⟨i,p,?_,hp⟩
    show f i p ∈ C
    rw [hp]
    exact hx
  · intro x hx
    apply closure_subset_iff_isClosed.mp
    intro y hy
    have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
    obtain ⟨i,hyR⟩ := hCover y
    have hxR : x ∈ Set.range (f i) :=
      hxy.mem_open (hfOpen i).isOpen_range hyR
    obtain ⟨a,ha⟩ := hxR
    obtain ⟨b,hb⟩ := hyR
    have hab : f i a ⤳ f i b := by
      rw [ha,hb]
      exact hxy
    have hab' : a ⤳ b :=
      (hfOpen i).isEmbedding.isInducing.specializes_iff.mp hab
    have haC : a ∈ f i ⁻¹' C := by
      show f i a ∈ C
      rw [ha]
      exact hx
    have hClosed : IsClosed ({a} : Set (PrimeSpectrum k[X])) :=
      (hLocal i).2 a haC
    have hba : b = a := Set.mem_singleton_iff.mp
      (hab'.mem_closed hClosed (Set.mem_singleton _))
    exact Set.mem_singleton_iff.mpr (hb.symm.trans ((congrArg (f i) hba).trans ha))

end
end BiranII.NativeAttachingBinaryProperClosedFinite
