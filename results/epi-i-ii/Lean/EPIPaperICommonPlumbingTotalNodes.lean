import EPIPaperICommonPlumbingLiftNodes
import EPIPaperICommonPlumbingPresentation

/-! I, §7.1. Present both completed total rings over the same disk, keeping the fixed parameters of the normalization. -/

namespace EPI.FastChain.Plumbing
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K] {R Z Y : Scheme.{u}}
open Scheme.IdealSheafData Specialization
variable {i : Z ⟶ Y} {π : Y ⟶ Spec (.of (PowerSeries K))} {b : Z ⟶ Spec (.of K)}

section
/-! I, §7.1. The uniformizer acts injectively at every completed stalk of a flat family. -/
theorem atBase_flat {S : Type u} [CommRing S] (a : Y ⟶ Spec (.of S))
    [Flat a] (y : Y) : (atBase a y).Flat := by
  let p : PrimeSpectrum S := a y
  let e := Spec.stalkIso (.of S) p
  have h₁ : (algebraMap S (Localization.AtPrime p.asIdeal)).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ p.asIdeal.primeCompl)
  have h₂ : e.inv.hom.Flat := RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso e.inv)
  have w : CommRingCat.ofHom (algebraMap S (Localization.AtPrime p.asIdeal)) ≫ e.inv ≫
      a.stalkMap y = CommRingCat.ofHom (atBase a y) := by
    refine (Spec.algebraMap_stalkIso_inv_assoc (R := .of S) p (a.stalkMap y)).trans
      ((_ ≫= Scheme.Hom.germ_stalkMap a ⊤ y trivial).trans ?_)
    rfl
  rw [← CommRingCat.hom_ofHom (atBase a y),← w]
  exact (h₁.comp h₂).comp (Flat.stalkMap a y)

theorem atBase_regular [Flat π] (y : Y) :
    Function.Injective (fun a => atBase π y PowerSeries.X * a) := by
  let : Algebra (PowerSeries K) (Y.presheaf.stalk y) := (atBase π y).toAlgebra
  have : Module.Flat (PowerSeries K) (Y.presheaf.stalk y) := atBase_flat π y
  have h : (PowerSeries.X : PowerSeries K) ∈ nonZeroDivisors (PowerSeries K) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr PowerSeries.X_ne_zero
  exact Module.Flat.isSMulRegular_of_nonZeroDivisors (M:=Y.presheaf.stalk y) h

theorem completed_regular [Flat π] [IsLocallyNoetherian Y] (y : Y) :
    ∀ a, localBase π y PowerSeries.X * a = 0 → a = 0 := by
  have h : IsSMulRegular (Y.presheaf.stalk y) (atBase π y PowerSeries.X) := atBase_regular y
  have hc := IsSMulRegular.of_flat (S:=formalRing (Y.presheaf.stalk y)) h
  intro a ha
  exact hc (ha.trans (mul_zero _).symm)
end

section
/-! I, §7.1. The completed ring over the disk at a contracted pair of branches. -/
variable {f g : Spec (.of (PowerSeries K)) ⟶ Z} {x : Z}
variable [IsClosedImmersion i] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z] [Flat π]

theorem Lift.presented {t : Completion.PairedAt x f g} (d : Lift i π t)
    (e : f ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (l : g ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (q : IsPullback i b π (Completion.center K)) :
    Nonempty (Presented (localBase π (i x)) d.u d.v d.c) := by
  refine (actual_cut t e q).present ?_ (completed_regular _) d.left d.right d.vanishes d.product
  intro a
  change t.equiv (closedMap (l:=(i.stalkMap x).hom) (i.stalkMap_surjective x)
    (algebraMap _ (formalRing (Y.presheaf.stalk (i x))) (atBase π (i x) a))) = _
  rw [closedMap_of,show (i.stalkMap x).hom _ = _ from atBase_cut q x a]
  apply nodeBranch_ext
  · exact (t.jets.reads _).1.trans ((pull_scalars t.left e _).trans
      (branch K 0 |>.commutes _).symm)
  exact (t.jets.reads _).2.trans ((pull_scalars t.right l _).trans
    (branch K 1 |>.commutes _).symm)
end

section
/-! I, §7.1. Complete local equations on both sides of the four-point normalization. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open Coordinate
variable {ρ : R ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ R} {D : FourPoint ρ p b}
variable [IsSeparated ρ] [IsSeparated b] [IsClosedImmersion i]
    [IsLocallyNoetherian Y] [IsLocallyNoetherian Z] [Flat π]

/-- Both nodes, using one and the same disk and the four actual branch maps. -/
theorem presented_nodes (A : Reciprocal D) (q : IsPullback i b π (Completion.center K)) :
    (∃ d : Lift i π A.longPair,
      Nonempty (Presented (localBase π (i _)) d.u d.v d.c)) ∧
    ∃ d : Lift i π A.shortPair,
      Nonempty (Presented (localBase π (i _)) d.u d.v d.c) := by
  obtain ⟨⟨v⟩,⟨w⟩⟩ := both_nodes A q
  exact ⟨⟨v,v.presented (branch_over A 0) (branch_over A 1) q⟩,
    ⟨w,w.presented (branch_over A 2) (fourth_over A) q⟩⟩
end

end
end EPI.FastChain.Plumbing
