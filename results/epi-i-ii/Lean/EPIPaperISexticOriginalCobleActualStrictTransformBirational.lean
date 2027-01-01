import EPIPaperISexticOriginalCobleActualStrictTransformPuncture
import EPIPaperISexticOriginalCobleActualPuncturedSexticIso
import EPIPaperISexticOriginalQuotientIntegral
import Mathlib.AlgebraicGeometry.Birational.Birational

/-! The original schematic strict transform is birational over the original
sextic. The witnesses are the actual two punctured open immersions. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleCurvePuncturedOpen_contains_generic :
    genericPoint (LiteralSexticQuotientProj K) ∈ originalCobleCurvePuncturedOpen K := by
  let Q := LiteralSexticQuotientProj K
  let η := genericPoint Q
  let q := literalSexticOriginalQuotientToPlane K
  let _ : IsClosedImmersion q := literalSexticOriginalQuotientToPlane_isClosedImmersion K
  change q η ∉ Set.range (originalCobleMarkedPlanePoint K)
  rintro ⟨i,hi⟩
  have he : originalY0MarkedPoint K i = η := q.isClosedEmbedding.injective hi
  have hc : IsClosed ({η} : Set Q) := he ▸ originalY0MarkedPoint_isClosed K i
  have hAll : ({η} : Set Q) = Set.univ := hc.closure_eq.symm.trans
    (isGenericPoint_def.mp (genericPoint_spec Q))
  have hη (y : Q) : y = η :=
    Set.mem_singleton_iff.mp (hAll.ge (Set.mem_univ y))
  have hf : (⟨0,0⟩ : ActualE0PairIndex) ≠ ⟨1,0⟩ := by decide
  exact hf (originalY0MarkedPoint_injective K
    ((hη (originalY0MarkedPoint K (0,0))).trans (hη (originalY0MarkedPoint K (1,0))).symm))

theorem originalCoblePuncturedSexticToCurve_isDominant :
    IsDominant (originalCoblePuncturedSexticToCurve K) := by
  let Q := LiteralSexticQuotientProj K
  let η := genericPoint Q
  let d := originalCoblePuncturedSexticToCurve K
  let _ : IsOpenImmersion d := originalCoblePuncturedSexticToCurve_isOpenImmersion K
  have he : d.opensRange = originalCobleCurvePuncturedOpen K :=
    originalCoblePuncturedSexticToCurve_opensRange K
  have hm : η ∈ d.opensRange := he.ge (originalCobleCurvePuncturedOpen_contains_generic K)
  obtain ⟨x,hx⟩ := Scheme.Hom.mem_opensRange.mp hm
  constructor
  rw [DenseRange, dense_iff_closure_eq]
  have hs : ({η} : Set Q) ⊆ Set.range d := Set.singleton_subset_iff.mpr ⟨x,hx⟩
  have hc := closure_mono hs
  rw [isGenericPoint_def.mp (genericPoint_spec Q)] at hc
  exact Set.Subset.antisymm (Set.subset_univ _) hc

theorem originalCobleActualStrictTransformToCurve_birationalOver :
    Scheme.BirationalOver (originalCobleActualStrictTransformToCurve K)
      (𝟙 (LiteralSexticQuotientProj K)) := by
  let v := (originalCoblePuncturedSexticToOld K).toImage
  let d := originalCoblePuncturedSexticToCurve K
  let h := originalCobleActualStrictTransformToCurve K
  let idQ : LiteralSexticQuotientProj K ⟶ LiteralSexticQuotientProj K := 𝟙 _
  let _ : IsOpenImmersion v := originalCoblePuncturedSexticToActualStrictTransform_isOpenImmersion K
  let _ : IsOpenImmersion d := originalCoblePuncturedSexticToCurve_isOpenImmersion K
  let _ : IsDominant v := originalCoblePuncturedSexticToActualStrictTransform_isDominant K
  let _ : IsDominant d := originalCoblePuncturedSexticToCurve_isDominant K
  have hv : Scheme.BirationalOver d h :=
    Scheme.Hom.birationalOver v h d (originalCobleActualStrictTransformToCurve_on_punctured K)
  have hd : Scheme.BirationalOver d idQ := Scheme.Hom.birationalOver d idQ d (Category.comp_id d)
  exact hv.symm.trans hd

end EPIPaperISexticProj.E0AlgebraicSpecialization
