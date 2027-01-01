import EPIPaperISexticOriginalCobleOldActualTenCentreSeparatorFibrePolynomial
import EPICommRingPushoutOfSurjKernel

/-! The actual cut chart of the original left Rees projection has a
genuine schematic marked fibre Spec K[T]. Its variable is the literal
old numerator/denominator ratio, and the bottom arrow is the originally
labelled affine plane point, not a new point chosen from the quotient. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIOneMarkedRees EPI.CobleReesSeparatorCut
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0 A743 TwoOpenRees
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev I := OriginalCobleOldCoordinateCenter K
private abbrev p (i : Fin 10) := originalCobleAffineOrderedMark K i
private abbrev J (i : Fin 10) := markedIdeal (p K i)
private abbrev a (i : Fin 10) := originalCobleOldRosterA K i
private abbrev b (i : Fin 10) := originalCobleOldRosterB K i

private theorem original_pointEval_eq_rees_tuple_eval (i : Fin 10) :
    (pointEval (a K i) (b K i)).toRingHom = MvPolynomial.eval (markCoordinate (p K i)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact (MvPolynomial.aeval_C _ c).trans (MvPolynomial.eval_C c).symm
  · intro k
    rw [show (pointEval (a K i) (b K i)).toRingHom (MvPolynomial.X k) =
      (if k=0 then a K i else b K i) from MvPolynomial.aeval_X _ k,MvPolynomial.eval_X]
    fin_cases k <;> rfl

private theorem mapped_centres_agree (i : Fin 10) (s : Poly₂ K) (t : actualReesIndex (I K))
    (hI : (I K).map (algebraMap (Poly₂ K) (Localization.Away s)) =
      (J K i).map (algebraMap (Poly₂ K) (Localization.Away s))) :
    (I K).map (coefficient (I K) t s) = (J K i).map (coefficient (I K) t s) := by
  let c := coefficient (I K) t s
  let l : Poly₂ K →+* Localization.Away s := algebraMap _ _
  let f : Localization.Away s →+* Cut (I K) t s := IsLocalization.Away.lift s (coefficient_unit (I K) t s)
  have hf : f.comp l = c := IsLocalization.Away.lift_comp s (coefficient_unit (I K) t s)
  calc
    (I K).map c = ((I K).map l).map f :=
      (congrArg (fun g => (I K).map g) hf.symm).trans (Ideal.map_map l f).symm
    _ = ((J K i).map l).map f := congrArg (Ideal.map f) hI
    _ = (J K i).map c := (Ideal.map_map l f).trans (congrArg (fun g => (J K i).map g) hf)

theorem original_actual_ten_centre_separator_polynomial_fibre_cartesian
    (i : Fin 10) (j : Fin 2) (s : Poly₂ K) (t : Fin 2 → actualReesIndex (I K))
    (hs : s ≠ 0) (ht : ∀ k, (t k).val = s * markedGenerator (p K i) k)
    (hI : (I K).map (algebraMap (Poly₂ K) (Localization.Away s)) =
      (J K i).map (algebraMap (Poly₂ K) (Localization.Away s)))
    (hKeep : IsCoprime (J K i) (Ideal.span (Set.singleton s))) :
    let C := Cut (I K) (t j) s
    let c := coefficient (I K) (t j) s
    ∃ q : C →+* Polynomial K,
      IsPullback (Spec.map (CommRingCat.ofHom q)) (Spec.map (CommRingCat.ofHom Polynomial.C))
        (Spec.map (CommRingCat.ofHom c)) (affineSpecAt (a K i) (b K i)) ∧
      q (includeChart (I K) (t j) s
        (reesChartRatio (I K) (t j) (t (originalOldOtherNativeIndex j)))) = Polynomial.X := by
  let C := Cut (I K) (t j) s
  let c : Poly₂ K →+* C := coefficient (I K) (t j) s
  let U := Ideal.span (Set.singleton (c (t j).val))
  let r := (pointEval (a K i) (b K i)).toRingHom
  obtain ⟨E,hC,hR⟩ := original_actual_ten_centre_old_separator_radius_quotient_polynomial K i j s t hs ht hI hKeep
  let q : C →+* Polynomial K := E.toRingHom.comp (Ideal.Quotient.mk U)
  have hKer : q.ker = U := by
    ext x
    rw [RingHom.mem_ker]
    change E (Ideal.Quotient.mk U x) = 0 ↔ x ∈ U
    constructor
    · intro hx
      exact Ideal.Quotient.eq_zero_iff_mem.mp (E.injective (hx.trans (map_zero E).symm))
    · intro hx
      exact (congrArg E (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero E)
  have hr : r.ker = J K i := originalPointEval_ker_eq_markedIdeal _ _
  have hU : U = (J K i).map c :=
    (coefficient_principal (I K) (t j) s).symm.trans (mapped_centres_agree K i s (t j) hI)
  have hPush : q.ker = r.ker.map c :=
    hKer.trans (hU.trans (congrArg (Ideal.map c) hr).symm)
  have hrSurj : Function.Surjective r := fun z => ⟨MvPolynomial.C z,MvPolynomial.aeval_C _ z⟩
  have hqSurj : Function.Surjective q :=
    E.surjective.comp (Ideal.Quotient.mk_surjective (I := U))
  let f := CommRingCat.ofHom c
  let g := CommRingCat.ofHom r
  let f' := CommRingCat.ofHom q
  let g' := CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)
  have hSq : f ≫ f' = g ≫ g' := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change q (c x) = Polynomial.C (r x)
    exact (hC x).trans (congrArg Polynomial.C (RingHom.congr_fun (original_pointEval_eq_rees_tuple_eval K i) x).symm)
  exact ⟨q,isPullback_SpecMap_of_isPushout f g f' g'
    (EPI.CommRingPushoutOfSurjKernel.isPushout f g f' g' hrSurj hqSurj hPush hSq),hR⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
