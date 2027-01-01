import EPIPaperISexticOriginalCobleOldIndividualExceptionalCutIdeal
import EPIPaperISexticOriginalCobleOldReesExceptionalChartEquation

/-! On the same physical selected separator Spec, the aggregate old J
and the individual exceptional fibre I(E_i) have the same native
radius equation. No identification of components on another model. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero
open EPIOneMarkedRees EPI.CobleReesSeparatorCut Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev I := OriginalCobleOldCoordinateCenter K

theorem original_coble_old_exceptional_product_on_same_separator_Spec
    (t : actualReesIndex (I K)) (s : Poly₂ K) :
    let a := originalCobleOldActualSeparatorLeftArrow K t s ≫ originalCobleOldLeftEmbedding K
    let C := CommRingCat.of (Cut (I K) t s)
    let u := coefficient (I K) t s t.val
    (originalCobleOldExceptionalIdeal K).comap a =
      ofIdealTop ((Ideal.span (Set.singleton u)).map (Scheme.ΓSpecIso C).inv.hom) := by
  let J := originalCobleOldExceptionalIdeal K
  let B := CommRingCat.of (actualReesChart (I K) t)
  let C := CommRingCat.of (Cut (I K) t s)
  let f := originalCobleOldReesAffineToGlued K t
  let ℓ : B ⟶ C := CommRingCat.ofHom (includeChart (I K) t s)
  let u : B := originalCobleOldReesChartCoeff K t
  let v : C := coefficient (I K) t s t.val
  let P : Ideal B := Ideal.span (Set.singleton u)
  have hJ : J.comap f = ofIdealTop (P.map (Scheme.ΓSpecIso B).inv.hom) := by
    have hSpan : P.map (Scheme.ΓSpecIso B).inv.hom =
        Ideal.span (Set.singleton ((Scheme.ΓSpecIso B).inv u)) := by
      change (Ideal.span (Set.singleton u)).map (Scheme.ΓSpecIso B).inv.hom = _
      rw [Ideal.map_span]
      exact congrArg (fun S : Set Γ(Spec B,⊤) => Ideal.span S)
        (Set.image_singleton (f := fun x : B => (Scheme.ΓSpecIso B).inv.hom x) (a := u))
    exact (originalCobleOldReesExceptionalIdeal_on_spec_chart K t).trans
      (congrArg (fun D : Ideal Γ(Spec B,⊤) => ofIdealTop D) hSpan.symm)
  have hl : P.map ℓ.hom = Ideal.span (Set.singleton v) := by
    change (Ideal.span (Set.singleton u)).map ℓ.hom = _
    rw [Ideal.map_span]
    exact congrArg (fun S : Set C => Ideal.span S)
      (Set.image_singleton (f := fun x : B => ℓ.hom x) (a := u))
  change J.comap (Spec.map ℓ ≫ f) =
    ofIdealTop ((Ideal.span (Set.singleton v)).map (Scheme.ΓSpecIso C).inv.hom)
  exact (comap_comp J (Spec.map ℓ) f).trans
    ((congrArg (fun D : (Spec B).IdealSheafData => D.comap (Spec.map ℓ)) hJ).trans
      ((comap_ofIdealTop_map_ΓSpecIso_inv ℓ P).trans
        (congrArg (fun D : Ideal C => ofIdealTop (D.map (Scheme.ΓSpecIso C).inv.hom)) hl)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
