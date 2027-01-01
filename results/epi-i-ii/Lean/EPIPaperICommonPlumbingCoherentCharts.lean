import EPIPaperICommonPlumbingCompatibleRoots
import EPIPaperICommonDescentHorizontalIdeal
import EPIPaperICommonPlumbingRamification

/-! I, §7.2. The pair of actual arcs admits uniformizations in the chosen tower. -/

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
/-! I, §7.2. Choose compatible uniformizers after ramification at a given marked pair of branches. -/
open Thickness (fromPoint at_self at_comp at_local)
variable {x : Z} {j : Z ⟶ R} {π' : R ⟶ Spec (.of (PowerSeries K))}
  {w : R ⟶ Y} {e : ℕ}
variable [IsClosedImmersion i] [IsClosedImmersion j] {f g : Spec (.of (PowerSeries K)) ⟶ Z}
    {t : Completion.PairedAt x f g}
variable [IsLocallyNoetherian Z] [IsLocallyNoetherian R] [Flat π'] [CharZero K] [IsAlgClosed K]

theorem Lift.tower (d : Lift i π t)
    (a : f ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (l : g ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    {m : ℕ} (S : Uniformization (localBase π (i x)) (specializeAt i t) d.u d.v m)
    (p : j ≫ w = i) (he : e ≠ 0) (b₀ : w ≫ π = π' ≫ powerBase K he)
    (s : IsPullback j b π' (Completion.center K)) :
    ∃ U : Uniformization (localBase π' (j x)) (specializeAt j t)
      (transport p x d.u) (transport p x d.v) (m*e),
      PowerSeries.expand e he S.q.toPowerSeries = U.q.toPowerSeries^e := by
  have h : S.q.toPowerSeries^m = d.c :=
    Descent.base_inj S ((Descent.equation S).symm.trans d.product)
  let D := d.change p he b₀
  obtain ⟨q⟩ := D.presented a l s
  refine Presented.compatible he q ?_ D.left D.right S.nz h
  intro v
  change t.equiv (closedMap (l:=(j.stalkMap x).hom) (j.stalkMap_surjective x)
    (algebraMap _ (formalRing (R.presheaf.stalk (j x))) (atBase π' (j x) v))) = _
  rw [closedMap_of,show (j.stalkMap x).hom _ = _ from atBase_cut s x v]
  apply nodeBranch_ext
  · exact (t.jets.reads _).1.trans ((pull_scalars t.left a _).trans
      (branch K 0 |>.commutes _).symm)
  exact (t.jets.reads _).2.trans ((pull_scalars t.right l _).trans
    (branch K 1 |>.commutes _).symm)
end

end
end EPI.FastChain.Plumbing
