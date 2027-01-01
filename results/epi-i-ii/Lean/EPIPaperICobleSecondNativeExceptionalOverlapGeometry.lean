import EPIPaperICobleSecondNativeExceptionalQuotient

/-! The two native overlap ring maps induce the real open overlap, and
both principal-quotient restrictions are its actual Cartesian reductions. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII HomogeneousLocalization
open scoped AlgebraicGeometry

universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)

local notation "G" => reesAlgebra.grade I
local notation "m" z:arg => actualReesMonomial I z

abbrev ambientNativeChartArrow (z : actualReesIndex I) :=
  Proj.awayι G (m z) (reesAlgebra.monomialDegreeOne_mem_grade z.property.1) Nat.zero_lt_one

abbrev ambientNativeOverlapArrow :=
  Proj.awayι G (m t * m s)
    (SetLike.mul_mem_graded (reesAlgebra.monomialDegreeOne_mem_grade t.property.1)
      (reesAlgebra.monomialDegreeOne_mem_grade s.property.1)) (by decide : 0 < 1 + 1)

/-- The same ring-level left restriction is the actual open geometry. -/
theorem ambientNativeOverlap_left :
    Spec.map (CommRingCat.ofHom (reesOverlapLeftRing I t s)) ≫ ambientNativeChartArrow I t =
      ambientNativeOverlapArrow I t s :=
  Proj.SpecMap_awayMap_awayι (𝒜 := G)
    (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.zero_lt_one
    (reesAlgebra.monomialDegreeOne_mem_grade s.property.1) rfl

/-- The right ring restriction uses the same product, with the canonical
commutativity transport, not a separately selected intersection. -/
theorem ambientNativeOverlap_right :
    Spec.map (CommRingCat.ofHom (cobleSecondNativeOverlapRight I t s)) ≫
      ambientNativeChartArrow I s = ambientNativeOverlapArrow I t s :=
  Proj.SpecMap_awayMap_awayι (𝒜 := G)
    (reesAlgebra.monomialDegreeOne_mem_grade s.property.1) Nat.zero_lt_one
    (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (mul_comm (m t) (m s))

/-- The left reduction square is the literal Spec pullback of the actual
native overlap restriction and actual principal exceptional quotient. -/
theorem exceptionalNativeOverlap_left_cartesian :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nativeExceptionalOverlapIdeal I t s))))
      (Spec.map (CommRingCat.ofHom (nativeExceptionalOverlapLeft I t s)))
      (Spec.map (CommRingCat.ofHom (reesOverlapLeftRing I t s)))
      (Spec.map (CommRingCat.ofHom (nativeExceptionalChartQuotient I t))) := by
  let f := reesOverlapLeftRing I t s
  let q := nativeExceptionalChartQuotient I t
  let d := Ideal.Quotient.mk (nativeExceptionalOverlapIdeal I t s)
  let k := nativeExceptionalOverlapLeft I t s
  have h : d.comp f = k.comp q := (Ideal.quotientMap_comp_mk
    (Ideal.map_le_iff_le_comap.mp le_rfl)).symm
  have hk : (RingHom.ker q).map f = RingHom.ker d := by
    change (RingHom.ker (Ideal.Quotient.mk (nativeExceptionalIdeal I t))).map f =
      RingHom.ker (Ideal.Quotient.mk (nativeExceptionalOverlapIdeal I t s))
    rw [Ideal.mk_ker, Ideal.mk_ker]
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (BiranII.SurjectiveKernelSquare.isPushout_of_surjective_ker_map
      f q d k Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective h hk)

theorem exceptionalNativeOverlap_right_cartesian :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nativeExceptionalOverlapIdeal I t s))))
      (Spec.map (CommRingCat.ofHom (nativeExceptionalOverlapRight I t s)))
      (Spec.map (CommRingCat.ofHom (cobleSecondNativeOverlapRight I t s)))
      (Spec.map (CommRingCat.ofHom (nativeExceptionalChartQuotient I s))) := by
  let f := cobleSecondNativeOverlapRight I t s
  let q := nativeExceptionalChartQuotient I s
  let d := Ideal.Quotient.mk (nativeExceptionalOverlapIdeal I t s)
  let k := nativeExceptionalOverlapRight I t s
  have h : d.comp f = k.comp q := (Ideal.quotientMap_comp_mk
    (Ideal.map_le_iff_le_comap.mp (nativeExceptionalOverlap_rightIdeal I t s).le)).symm
  have hk : (RingHom.ker q).map f = RingHom.ker d := by
    change (RingHom.ker (Ideal.Quotient.mk (nativeExceptionalIdeal I s))).map f =
      RingHom.ker (Ideal.Quotient.mk (nativeExceptionalOverlapIdeal I t s))
    rw [Ideal.mk_ker, Ideal.mk_ker]
    exact nativeExceptionalOverlap_rightIdeal I t s
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (BiranII.SurjectiveKernelSquare.isPushout_of_surjective_ker_map
      f q d k Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective h hk)

end EPIPaperI.CobleSecondBlowupChart
