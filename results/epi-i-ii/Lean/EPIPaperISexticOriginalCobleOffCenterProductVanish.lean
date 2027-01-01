import EPIPaperISexticOriginalCoblePuncturedSheafifiedProduct
import EPIPaperISexticOriginalCoblePlaneSexticSheafifiedProduct
import EPIPaperISexticOriginalCobleOldNativeVanishingHom

/-! True off-center vanishing for the actual original strict-transform
ideal times the actual old pulled twist. Descend through the native
unit, divide by the actual sextic, and use the strict original
negative plane twist vanishing. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.SchemeActualIdealTimesModule
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.OriginalNativeOffOpenUnit
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleOldStrictTransformTwist_offCenter_zero (d : ℕ) (hd : d < 6)
    (s : Γ(OriginalCobleStrictTransformTwist K (d : ℤ), originalCobleOldPuncturedOpen K)) :
    s = 0 := by
  let Y := OriginalCobleGluedOldArm K
  let π := originalCobleGluedOldProjection K
  let U := originalCobleMarkedPlaneComplement K
  let V := originalCobleOldPuncturedOpen K
  let M := Proj.twistingSheaf (planeGrade K) (d : ℤ)
  let L := (pullback π).obj M
  let J := originalCobleStrictTransformIdeal K
  let I := (literalSexticOriginalQuotientToPlane K).ker
  let jV := Scheme.Modules.Hom.app (X := Y) (inclusion J L) V
  let z : Γ(L,V) := jV s
  have hz : z ∈ (idealTimesModule J L).toSubmodule.obj (op V) := s.property
  have hOff : IsIso (π.resLE U (π ⁻¹ᵁ U) le_rfl) := by
    rw [π.resLE_eq_morphismRestrict]
    exact originalCobleGluedOldProjection_restrict_isIso K
  let η := originalCoblePlanePunctureUnit K M
  have hη : Function.Surjective η :=
    (native_pullback_unit_app_bijective_on_isomorphic_open π U hOff M U le_rfl).2
  obtain ⟨x,hx⟩ := hη z
  have hxP : x ∈ (idealTimesModule I M).toSubmodule.obj (op U) :=
    originalCoblePlanePunctureUnit_reflects_product K M x (hx.symm ▸ hz)
  let x' : Γ((idealTimesModule I M).toSheafOfModules,U) := ⟨x,hxP⟩
  let F := originalCoblePlaneSexticMulToPositive K d (Nat.le_of_lt hd)
  obtain ⟨t,ht⟩ := originalCoblePlaneSexticMul_product_preimage K d (Nat.le_of_lt hd) U x'
  have hNeg : -(↑(6-d) : ℤ) < 0 := by
    have hp : 0 < 6-d := Nat.sub_pos_of_lt hd
    exact neg_lt_zero.mpr (by exact_mod_cast hp)
  have hZero := originalCobleMarkedComplement_negative_zero K _ hNeg t
  have hxZero : x = 0 := by
    change F.app U t = x at ht
    exact ht.symm.trans ((congrArg (F.app U).hom hZero).trans (map_zero (F.app U).hom))
  apply inclusion_app_injective (Y := Y) J L V
  change z = jV 0
  exact hx.symm.trans ((congrArg η.hom hxZero).trans
    ((map_zero η.hom).trans (map_zero jV.hom).symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
