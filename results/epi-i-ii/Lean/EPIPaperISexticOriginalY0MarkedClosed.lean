import EPIPaperISexticOriginalY0CoefficientSection
import EPIPaperISexticOriginalY0MarkedFieldPoint
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The actual original ten marked K-arrows are sections over their own
coefficients. This gives closed points in the original quotient Proj,
without assuming a Jacobson property of that Proj. -/
noncomputable section

open AlgebraicGeometry CategoryTheory
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalY0MarkedFieldPoint_section (i : ActualE0PairIndex) :
    originalY0MarkedFieldPoint K i ≫ originalY0CoefficientStructure K =
      𝟙 (Spec (CommRingCat.of K)) := by
  have hread : (originalY0MarkedAffineRead K i).comp (algebraMap K (AffineImageRing K)) =
      RingHom.id K := by
    apply RingHom.ext
    intro c
    change originalY0MarkedAffineRead K i (algebraMap K (AffineImageRing K) c) = c
    unfold originalY0MarkedAffineRead
    exact actualAffineImageParamRead_scalar K _ _ c
  change (Spec.map (CommRingCat.ofHom (originalY0MarkedAffineRead K i)) ≫
      originalY0SpecInclusion K) ≫ originalY0CoefficientStructure K = _
  rw [Category.assoc, originalY0SpecInclusion_overCoeff, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, hread, CommRingCat.ofHom_id, Spec.map_id]

theorem originalY0MarkedFieldPoint_isClosedImmersion (i : ActualE0PairIndex) :
    IsClosedImmersion (originalY0MarkedFieldPoint K i) := by
  let : Subsingleton (Spec (CommRingCat.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  exact AlgebraicGeometry.isClosedImmersion_of_comp_eq_id (originalY0CoefficientStructure K)
    (originalY0MarkedFieldPoint K i) (originalY0MarkedFieldPoint_section K i)

theorem originalY0MarkedPoint_isClosed (i : ActualE0PairIndex) :
    IsClosed ({originalY0MarkedPoint K i} : Set (LiteralSexticQuotientProj K)) := by
  let : Subsingleton (Spec (CommRingCat.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  let : IsClosedImmersion (originalY0MarkedFieldPoint K i) :=
    originalY0MarkedFieldPoint_isClosedImmersion K i
  have hrange : Set.range (originalY0MarkedFieldPoint K i) =
      ({originalY0MarkedPoint K i} : Set (LiteralSexticQuotientProj K)) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact Set.mem_singleton_iff.mpr
        ((congrArg (fun w : Spec (CommRingCat.of K) => originalY0MarkedFieldPoint K i w)
          (Subsingleton.elim x (originalY0FieldOrigin K))).trans
            (originalY0MarkedFieldPoint_read K i))
    · intro hz
      exact ⟨originalY0FieldOrigin K,
        (originalY0MarkedFieldPoint_read K i).trans (Set.mem_singleton_iff.mp hz).symm⟩
  have hclosed : IsClosed (Set.range (originalY0MarkedFieldPoint K i)) :=
    (originalY0MarkedFieldPoint K i).isClosedEmbedding.isClosed_range
  rw [hrange] at hclosed
  exact hclosed

end EPIPaperISexticProj.E0AlgebraicSpecialization
