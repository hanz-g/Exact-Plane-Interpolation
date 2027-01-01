import BiranIIOriginalMarkedCoordinateRegularPair
import TauCeti.AlgebraicGeometry.Blowup.CenterFiber
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import Mathlib.RingTheory.Regular.RegularSequence

/-! The actual original centered étale coordinate chart, not a replacement
polynomial plane. Its precise native Rees exceptional fibre is the
projective line over the original mark's coefficient quotient A/kerρ.
The *literal pullback* of degree -1 on that Rees chart has zero
cohomology in EVERY degree. The quotient point is the original ρ. -/
namespace BiranII.NativeEtaleMarkedExceptionalMinusOne
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalMarkedCoordinateRegularPair
open RingTheory.Sequence
open scoped AlgebraicGeometry nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable (coord : MvPolynomial (Fin 2) k →ₐ[k] A) (ρ : A →ₐ[k] k)
variable (hKer : RingHom.ker ρ.toRingHom =
  Ideal.span (Set.range fun i : Fin 2 => coord (MvPolynomial.X i)))
variable (hEtale : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom)))

include hKer hEtale in
theorem actual_native_etale_marked_weakly_regular_pair :
    let J : Ideal A := RingHom.ker ρ.toRingHom
    let a := coord (MvPolynomial.X (0 : Fin 2))
    let b := coord (MvPolynomial.X (1 : Fin 2))
    IsWeaklyRegular A [a,b] ∧ Ideal.ofList [a,b] = J := by
  intro J a b
  obtain ⟨_haJ,_hbJ,hSpan,ha,_hb,hBar⟩ :=
    actual_original_marked_coordinate_regular_pair coord ρ hKer hEtale
  have hSet : {x : A | x ∈ [a,b]} = ({a,b} : Set A) := by
    ext x
    simp
  refine ⟨?_,(congrArg Ideal.span hSet).trans hSpan⟩
  rw [isWeaklyRegular_cons_iff,isWeaklyRegular_singleton_iff]
  have ha' : IsLeftRegular a := (isRegular_iff_mem_nonZeroDivisors.mpr ha).left
  refine ⟨isLeftRegular_iff.mp ha',?_⟩
  change IsSMulRegular (QuotSMulTop a A) b
  unfold QuotSMulTop
  rw [← Submodule.ideal_span_singleton_smul,Ideal.smul_eq_mul,Ideal.mul_top]
  have hb' : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({a} : Set A)) b) :=
    (isRegular_iff_mem_nonZeroDivisors.mpr hBar).left
  intro x y hxy
  change Ideal.Quotient.mk (Ideal.span ({a} : Set A)) b * x =
    Ideal.Quotient.mk (Ideal.span ({a} : Set A)) b * y at hxy
  exact hb' hxy


include hKer hEtale in
theorem actual_native_etale_marked_exceptional_minus_one :
    let J : Ideal A := RingHom.ker ρ.toRingHom
    let S := A ⧸ J
    ∃ r : projectiveLine S ⟶ Proj (reesAlgebra.grade J),
      IsPullback r (projectiveLine S ↘ Spec (CommRingCat.of S))
        (Proj.toSpecCoeff (reesAlgebra.grade J))
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) ∧
      (∀ q : ℕ, Subsingleton (Cohomology ((Scheme.Modules.pullback r).obj
        (Proj.twistingSheaf (reesAlgebra.grade J) (-1))) q)) ∧
      ∃ e : Spec (CommRingCat.of k) ≅ Spec (CommRingCat.of S),
        e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
          Spec.map (CommRingCat.ofHom ρ.toRingHom) := by
  intro J S
  let a := coord (MvPolynomial.X (0 : Fin 2))
  let b := coord (MvPolynomial.X (1 : Fin 2))
  have hPair : IsWeaklyRegular A [a,b] ∧ Ideal.ofList [a,b] = J :=
    actual_native_etale_marked_weakly_regular_pair coord ρ hKer hEtale
  let E := (ofIdealTop (J.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)).comap
    (Proj.toSpecCoeff (reesAlgebra.grade J))
  let e₀ : E.subscheme ≅ projectiveLine S :=
    affineBlowupExceptionalIsoProjectiveLine hPair.1 hPair.2
  let r : projectiveLine S ⟶ Proj (reesAlgebra.grade J) := e₀.inv ≫ E.subschemeι
  have hPB : IsPullback r (projectiveLine S ↘ Spec (CommRingCat.of S))
      (Proj.toSpecCoeff (reesAlgebra.grade J))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) :=
    isPullback_affineBlowupExceptionalIsoProjectiveLine hPair.1 hPair.2
  let G := TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)
  let L := Proj.twistingSheaf (reesAlgebra.grade J) (-1)
  let T := Proj.twistingSheaf G (-1)
  let eTw : (Scheme.Modules.pullback r).obj L ≅ T :=
    affineBlowupExceptionalProjSymmetricAlgebraPullbackTwistingSheafIso hPair.1 hPair.2 (-1)
  have hT (q : ℕ) : Subsingleton (Cohomology T q) := by
    cases q with
    | zero =>
        exact TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg
          (n := -1) (by norm_num) (Pi.basisFun S (Fin 2))
    | succ q =>
        exact (Pi.basisFun S (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
          (m := -1) (by norm_num) (Nat.zero_lt_succ q)
  have hs : Function.Surjective ρ.toRingHom := by
    intro c
    refine ⟨algebraMap k A c,?_⟩
    simp
  let eQ : S ≃+* k := ρ.toRingHom.quotientKerEquivOfSurjective hs
  have hComp : eQ.toRingHom.comp (Ideal.Quotient.mk J) = ρ.toRingHom :=
    RingHom.ext (fun x => RingHom.quotientKerEquivOfSurjective_apply_mk hs x)
  let e := Scheme.Spec.mapIso eQ.toCommRingCatIso.op
  refine ⟨r,hPB,fun q => (Scheme.Modules.subsingleton_cohomology_congr eTw q).mpr (hT q),e,?_⟩
  change Spec.map (CommRingCat.ofHom eQ.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
      Spec.map (CommRingCat.ofHom ρ.toRingHom)
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp,hComp]

end
end BiranII.NativeEtaleMarkedExceptionalMinusOne
