import EPIPaperISexticOriginalCobleExceptionalOnEveryOldReesChart

/-! Actual old Coble left Rees chart radius change. The ratio uses the
original two nonzero homogeneous members of the same ten-mark center.
It is primitive to the old arm, not the second W Rees ratio. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open BiranII HomogeneousLocalization EPI.Roster
open EPIPaperI.ActualPlaneChartZero
set_option autoImplicit false
noncomputable section
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev OldReesCenterIndex := actualReesIndex (OriginalCobleOldCoordinateCenter K)
abbrev OldReesRadiusChart (s : OldReesCenterIndex K) :=
  actualReesChart (OriginalCobleOldCoordinateCenter K) s

def originalOldExceptionalRadiusRatio (s t : OldReesCenterIndex K) :
    OldReesRadiusChart K s :=
  Away.mk (reesAlgebra.grade (OriginalCobleOldCoordinateCenter K))
    (reesAlgebra.monomialDegreeOne_mem_grade s.property.1) 1
    (actualReesMonomial (OriginalCobleOldCoordinateCenter K) t)
    (by simpa using reesAlgebra.monomialDegreeOne_mem_grade t.property.1)

theorem original_old_exceptional_radius_times_ratio
    (s t : OldReesCenterIndex K) :
    originalCobleOldReesExceptionalRadius K s * originalOldExceptionalRadiusRatio K s t =
      algebraMap (Poly₂ K) (OldReesRadiusChart K s) t.val := by
  let J := OriginalCobleOldCoordinateCenter K
  let S := Localization.Away s.val
  let B := J.affineBlowup s.val S
  let e : OldReesRadiusChart K s ≃ₐ[Poly₂ K] B :=
    reesAlgebra.awayEquivAffineBlowup S s.property.1
  have hc (h : Poly₂ K) : e (algebraMap (Poly₂ K) (OldReesRadiusChart K s) h) =
      algebraMap (Poly₂ K) B h := e.commutes h
  have hr : (e (originalOldExceptionalRadiusRatio K s t) : S) =
      TauCeti.Localization.divBy t.val s.val :=
    congrArg Subtype.val
      (reesAlgebra.awayEquivAffineBlowup_apply_mk_monomialDegreeOne S s.property.1 t.property.1)
  change algebraMap (Poly₂ K) (OldReesRadiusChart K s) s.val *
    originalOldExceptionalRadiusRatio K s t = _
  apply e.injective
  rw [map_mul,hc,hc]
  apply Subtype.ext
  change algebraMap (Poly₂ K) S s.val * (e (originalOldExceptionalRadiusRatio K s t) : S) =
    algebraMap (Poly₂ K) S t.val
  rw [hr]
  exact TauCeti.Localization.algebraMap_mul_divBy (S := S) t.val s.val

theorem original_old_exceptional_radius_unit_transition
    (s t : OldReesCenterIndex K) :
    let B := OldReesRadiusChart K s
    let v := originalOldExceptionalRadiusRatio K s t
    let L := Localization.Away v
    let j := algebraMap B L
    IsUnit (j v) ∧
      j (originalCobleOldReesExceptionalRadius K s) * j v =
        j (algebraMap (Poly₂ K) B t.val) := by
  dsimp only
  constructor
  · exact IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (originalOldExceptionalRadiusRatio K s t)) _
  · rw [← map_mul, original_old_exceptional_radius_times_ratio]

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
