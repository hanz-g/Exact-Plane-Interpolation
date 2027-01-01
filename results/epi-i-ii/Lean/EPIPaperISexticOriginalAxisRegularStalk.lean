import EPIPaperISexticOriginalAxisLocalParameter
import EPIPaperISexticOriginalQuotientIntegral
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! The stalks of the actual original Q at its two named axis origins are
regular. No smoothness-to-regularity wrapper, substitute chart, or new
hypothesis on the comparison map is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
namespace EPIPaperISexticProj
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] (b : Bool)

def literalOriginalAxisSpecInclusion :
    Spec (CommRingCat.of (LiteralOriginalAxisNamedChart K b)) ⟶ LiteralSexticQuotientProj K :=
  Proj.awayι (literalSexticQuotientPiece K)
    (literalSexticGradedQuotientHom K (planeY K (literalOriginalAxisDen b)))
    ((literalSexticGradedQuotientHom K).map_mem (planeY_grade K (literalOriginalAxisDen b)))
    Nat.zero_lt_one

instance : IsOpenImmersion (literalOriginalAxisSpecInclusion K b) := by
  unfold literalOriginalAxisSpecInclusion
  infer_instance

def literalOriginalAxisNamedPoint : LiteralSexticQuotientProj K :=
  literalOriginalAxisSpecInclusion K b
    (literalOriginalAxisNamedPrime K b : Spec (CommRingCat.of (LiteralOriginalAxisNamedChart K b)))

def literalOriginalAxisStalkEquiv :
    (LiteralSexticQuotientProj K).presheaf.stalk (literalOriginalAxisNamedPoint K b) ≃+*
      LiteralOriginalAxisLocal K b := by
  let R := LiteralOriginalAxisNamedChart K b
  let p : Spec (CommRingCat.of R) := literalOriginalAxisNamedPrime K b
  let j := literalOriginalAxisSpecInclusion K b
  let _ : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (literalOriginalAxisSpecInclusion K b))
  let _ : IsIso (j.stalkMap p) := inferInstanceAs (IsIso (j.stalkMap p))
  let e := (asIso (j.stalkMap p)).commRingCatIsoToRingEquiv
  let d := (StructureSheaf.stalkIso R (literalOriginalAxisNamedPrime K b)).toRingEquiv
  exact e.trans d.symm

theorem literalOriginalAxisLocal_regular : IsRegularLocalRing (LiteralOriginalAxisLocal K b) := by
  let P := AffPlane K
  let R := LiteralOriginalAxisNamedChart K b
  let L := LiteralOriginalAxisLocal K b
  let p := (literalOriginalAxisNamedPrime K b).asIdeal
  let Q := LiteralSexticQuotientProj K
  let y := literalOriginalAxisNamedPoint K b
  let _ : IsIntegral Q := originalSexticQuotientProj_isIntegral K
  let _ : IsDomain (Q.presheaf.stalk y) := inferInstanceAs (IsDomain (Q.presheaf.stalk y))
  let e := (literalOriginalAxisStalkEquiv K b).symm
  let _ : IsDomain L := Function.Injective.isDomain e.toRingHom e.injective
  let _ : IsNoetherianRing R := isNoetherianRing_of_surjective P R
    (literalOriginalAxisPolynomialToChart K b) (literalOriginalAxisPolynomialToChart_surjective K b)
  let _ : IsNoetherianRing L := IsLocalization.isNoetherianRing p.primeCompl L inferInstance
  have hm : (IsLocalRing.maximalIdeal L).IsPrincipal :=
    ⟨⟨literalOriginalAxisLocalWrite K b (MvPolynomial.X (1 : Fin 2)),
      literalOriginalAxisLocal_maximal_transverse K b⟩⟩
  let _ : IsPrincipalIdealRing L :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain L).out 5 1).mp hm
  exact inferInstanceAs (IsRegularLocalRing L)

theorem literalOriginalAxisNamedStalk_regular :
    IsRegularLocalRing ((LiteralSexticQuotientProj K).presheaf.stalk
      (literalOriginalAxisNamedPoint K b)) :=
  let _ : IsRegularLocalRing (LiteralOriginalAxisLocal K b) := literalOriginalAxisLocal_regular K b
  IsRegularLocalRing.of_ringEquiv (literalOriginalAxisStalkEquiv K b).symm

end EPIPaperISexticProj
