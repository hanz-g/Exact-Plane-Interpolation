import EPIPaperISexticOriginalCobleOldSeparatorComponentIdeals
import EPIPaperISexticOriginalCobleOldSeparatorPrincipalResidual
import EPIPaperISexticOriginalCobleOldSeparatorRegularity

/-! Bring the exact contraction, exceptional equation and total sextic
equation back through the same native section equivalence on W. This is
one local Cartesian chart; the residual input is still an explicit premise. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero
open scoped AlgebraicGeometry

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem ideal_eq_span_of_equiv_read {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (P : Ideal A) (g : B)
    (h : P.map e.toRingHom = Ideal.span {g}) :
    P = Ideal.span {e.symm g} := by
  apply e.idealComapOrderIso.symm.injective
  change P.map e.toRingHom = (Ideal.span {e.symm g}).map e.toRingHom
  rw [Ideal.map_span, Set.image_singleton]
  exact h.trans (congrArg (fun z : B => Ideal.span ({z} : Set B)) (e.apply_symm_apply g).symm)

private theorem regular_equiv_symm {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (g : B) (hg : IsRegular g) : IsRegular (e.symm g) := by
  constructor
  · intro x y h
    apply e.injective
    apply hg.left
    simpa only [map_mul, e.apply_symm_apply] using congrArg e h
  · intro x y h
    apply e.injective
    apply hg.right
    simpa only [map_mul, e.apply_symm_apply] using congrArg e h

private theorem square_factor_equiv_symm {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (F u g : B) (h : F = u^2*g) :
    e.symm F = (e.symm u)^2 * e.symm g :=
  (congrArg e.symm h).trans
    ((map_mul e.symm (u^2) g).trans
      (congrArg (fun z : A => z * e.symm g) (map_pow e.symm u 2)))

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) (s : Poly₂ K)

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev W := originalCobleOldSeparatorAffineOpen K t s
private abbrev S := OriginalCobleOldSelectedCutRing K t s
private abbrev I := (literalSexticOriginalQuotientToPlane K).ker.comap (originalCobleGluedOldProjection K)
private abbrev e := originalCobleOldSeparatorSectionsEquiv K t s
private abbrev uCut := originalCobleOldSelectedCutException K t s
private abbrev fCut := originalCobleOldSelectedCutSextic K t s

theorem originalCobleOldSeparator_actual_local_Cartier_data
    (hs : s ≠ 0) (g : S K t s)
    (hp : (Ideal.span {uCut K t s}).IsPrime) (hg : g ∉ Ideal.span {uCut K t s})
    (hF : fCut K t s = (uCut K t s)^2*g) :
    ∃ u₀ g₀ F₀ : Γ(Y K,(W K t s).val),
      IsRegular u₀ ∧ IsRegular g₀ ∧
      (originalCobleOldExceptionalIdeal K).ideal (W K t s) = Ideal.span {u₀} ∧
      (originalCobleStrictTransformIdeal K).ideal (W K t s) = Ideal.span {g₀} ∧
      (I K).ideal (W K t s) = Ideal.span {F₀} ∧
      F₀ = u₀^2*g₀ ∧
      e K t s u₀ = uCut K t s ∧ e K t s g₀ = g ∧ e K t s F₀ = fCut K t s := by
  let q := e K t s
  let u := uCut K t s
  let F := fCut K t s
  let J := originalCobleOldExceptionalIdeal K
  let G := originalCobleStrictTransformIdeal K
  let W₀ := W K t s
  obtain ⟨hD,hu⟩ := originalCobleOldReesSeparator_domain_exception_regular K t s hs
  let _ : IsDomain (S K t s) := hD
  have hg₀ : g ≠ 0 := by
    intro hz
    apply hg
    rw [hz]
    exact Ideal.zero_mem _
  have hgReg : IsRegular g := IsRegular.of_ne_zero hg₀
  have hΓCut :
      ((G.ideal (originalCobleOldReesAffineOpen K t)).map (originalCobleOldReesBaseSections K t).hom).map
        (originalCobleOldSelectedCutMap K t s) = Ideal.span {g} :=
    originalCobleOldReesStrictTransformIdeal_separator_principal K t s g hu hp hg hF
  have hΓ : (G.ideal W₀).map q.toRingHom = Ideal.span {g} :=
    (originalCobleOldSeparatorIdeal_readback K t s G).trans hΓCut
  have hJ : (J.ideal W₀).map q.toRingHom = Ideal.span {u} :=
    originalCobleOldSeparatorExceptional_sections K t s
  have hI : ((I K).ideal W₀).map q.toRingHom = Ideal.span {F} :=
    originalCobleOldSeparatorTotalSextic_sections K t s
  exact ⟨q.symm u,q.symm g,q.symm F,
    regular_equiv_symm q u hu,regular_equiv_symm q g hgReg,
    ideal_eq_span_of_equiv_read q _ u hJ,ideal_eq_span_of_equiv_read q _ g hΓ,
    ideal_eq_span_of_equiv_read q _ F hI,square_factor_equiv_symm q F u g hF,
    q.apply_symm_apply u,q.apply_symm_apply g,q.apply_symm_apply F⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
