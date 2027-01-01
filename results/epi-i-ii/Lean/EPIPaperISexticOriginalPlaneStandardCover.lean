import EPIPaperISexticOriginalGlobalChartGlue

/-! The three actual degree-one target charts cover the full projective
plane. This is a statement about all homogeneous prime points. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

theorem literalSexticOriginalPlane_irrelevant_le_span :
    (HomogeneousIdeal.irrelevant (planeGrade K)).toIdeal ≤
      Ideal.span (Set.range (planeY K)) := by
  have hspan : Ideal.span (Set.range (planeY K)) = idealOfVars (Fin 3) K ^ 1 :=
    (pow_one _).symm
  intro p hp
  rw [hspan, mem_pow_idealOfVars_iff']
  simp only [HomogeneousIdeal.toIdeal_irrelevant, RingHom.mem_ker,
    GradedRing.projZeroRingHom_apply] at hp
  rw [show ((DirectSum.decompose (planeGrade K) p 0 : planeGrade K 0) :
      MvPolynomial (Fin 3) K) = homogeneousComponent 0 p from
      decomposition.decompose'_apply p 0, homogeneousComponent_zero, C_eq_zero] at hp
  intro d hd
  obtain rfl : d = 0 := by
    simpa [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] using hd
  exact hp

theorem literalSexticOriginalPlane_standardCover :
    (⨆ i : Fin 3, Proj.basicOpen (planeGrade K) (planeY K i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top (planeGrade K) (planeY K)
    (literalSexticOriginalPlane_irrelevant_le_span K)

def literalSexticOriginalPlaneAffineCover : (Proj (planeGrade K)).AffineOpenCover where
  I₀ := Fin 3
  X i := CommRingCat.of (PlaneChart K i)
  f i := literalSexticOriginalPlaneInclusion K i
  idx p := (Opens.mem_iSup.mp
    ((literalSexticOriginalPlane_standardCover K).ge (Set.mem_univ p))).choose
  covers p := by
    change p ∈ (Proj.awayι (planeGrade K) _ _ _).opensRange
    rw [Proj.opensRange_awayι]
    exact (Opens.mem_iSup.mp
      ((literalSexticOriginalPlane_standardCover K).ge (Set.mem_univ p))).choose_spec

theorem literalSexticOriginalPlaneAffineCover_f (i : Fin 3) :
    (literalSexticOriginalPlaneAffineCover K).openCover.f i =
      literalSexticOriginalPlaneInclusion K i :=
  rfl

end EPIPaperISexticProj
