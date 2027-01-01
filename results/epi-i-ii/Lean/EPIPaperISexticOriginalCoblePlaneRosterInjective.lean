import EPIPaperISexticOriginalCobleOldPlaneCenterBridge

/-! The *same* Coble marks on the old plane have distinct affine coordinate
pairs, using the original ordered field-valued arrows and the already proved
distinctness in Q. The calculation is not a new roster or a rank test. -/
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open EPIPaperI.ActualPlaneChartZero.NativeScheme (originalPlane)
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark (originalPointX₀)

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem originalCobleMarkedPlaneCoordinate_pair_injective :
    Function.Injective (fun i : ActualE0PairIndex =>
      (originalCobleMarkedPlaneCoordinate K i 0, originalCobleMarkedPlaneCoordinate K i 1)) := by
  intro i j h
  let q := literalSexticOriginalQuotientToPlane K
  let z := originalY0FieldOrigin K
  let _ : IsClosedImmersion q := literalSexticOriginalQuotientToPlane_isClosedImmersion K
  have hNative : (originalY0MarkedFieldPoint K i ≫ q) =
      (originalY0MarkedFieldPoint K j ≫ q) := by
    have hc := congrArg (fun v : K × K => originalPointX₀ v.1 v.2) h
    exact (originalCobleMarkedFieldPoint_old_plane K i).trans
      (hc.trans (originalCobleMarkedFieldPoint_old_plane K j).symm)
  have hValue (t : ActualE0PairIndex) :
      (originalY0MarkedFieldPoint K t ≫ q) z = q (originalY0MarkedPoint K t) :=
    (Scheme.Hom.comp_apply (originalY0MarkedFieldPoint K t) q z).trans
      (congrArg (fun x : LiteralSexticQuotientProj K => q x) (originalY0MarkedFieldPoint_read K t))
  have hAt : q (originalY0MarkedPoint K i) = q (originalY0MarkedPoint K j) :=
    (hValue i).symm.trans
      ((congrArg (fun f : Spec (CommRingCat.of K) ⟶ originalPlane K => f z) hNative).trans (hValue j))
  exact originalY0MarkedPoint_injective K (q.isClosedEmbedding.injective hAt)

/-- Reindex by the already proved original order k=2j+i. -/
theorem originalCobleFinTenPlaneCoordinate_pair_injective :
    Function.Injective (fun k : Fin 10 =>
      (originalCobleMarkedPlaneCoordinate K (originalCobleFinTenOrder k) 0,
        originalCobleMarkedPlaneCoordinate K (originalCobleFinTenOrder k) 1)) :=
  (originalCobleMarkedPlaneCoordinate_pair_injective K).comp originalCobleFinTenOrder.injective

end EPIPaperISexticProj.E0AlgebraicSpecialization
