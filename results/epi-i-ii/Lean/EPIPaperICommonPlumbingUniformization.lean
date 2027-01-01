import EPIPaperICommonPlumbingInvariantStalk
import EPIPaperICommonPlumbingTotalNodes

/-! I, §7.1. Uniformization on the specified arcs and compatibility of the completed maps with base change. -/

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
/-! I, §7.1. Uniformize an actual completed stalk with prescribed branches and measured thickness. -/
variable {f g : Spec (.of (PowerSeries K)) ⟶ Z} {x : Z}
variable [IsClosedImmersion i] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z] [Flat π]

theorem Lift.uniformize [CharZero K] [IsAlgClosed K] {t : Completion.PairedAt x f g}
    (d : Lift i π t) (e : f ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (l : g ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (q : IsPullback i b π (Completion.center K)) {m : ℕ} (hm : m ≠ 0)
    (u : ∃ w, IsUnit w ∧ d.c = PowerSeries.X^m * w) :
    Nonempty (Uniformization (localBase π (i x)) (specializeAt i t) d.u d.v m) := by
  obtain ⟨p⟩ := d.presented e l q
  refine p.uniformize ?_ d.left d.right hm u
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
/-! I, §7.1. The completion square respects the fixed central fibre, and power base change multiplies thickness. -/
open PowerSeries
variable {A B : Type u} [CommRing A] [CommRing B]
open AdicCompletion Specialization
variable {D : Type u} [CommRing D] [IsLocalRing A] [IsLocalRing B] [IsLocalRing D]
    {l : A →+* D} {j : B →+* D} {k : A →+* B}

theorem square_completed (a : Function.Surjective l) (b : Function.Surjective j)
    (h : (maximalIdeal A).map k ≤ maximalIdeal B) (comm : ∀ z, j (k z) = l z)
    (x : formalRing A) : closedMap b (onCompletion h x) = closedMap a x := by
  apply ext_evalₐ
  intro n
  unfold closedMap
  rw [reads_reduction,reads_reduction,reads_reduction]
  obtain ⟨s,t⟩ := Ideal.Quotient.mk_surjective (evalₐ (maximalIdeal A) n x)
  rw [← t]
  exact congrArg (Ideal.Quotient.mk _) (comm s)

theorem square_base {r : PowerSeries K →+* A} {s : PowerSeries K →+* B}
    {d : PowerSeries K →+* PowerSeries K}
    (h : (maximalIdeal A).map k ≤ maximalIdeal B)
    (comm : ∀ u, k (r u) = s (d u)) (v : PowerSeries K) :
    onCompletion h (completedBase r v) = completedBase s (d v) := by
  simp only [completedBase,RingHom.comp_apply,original,comm]

theorem thicker {c : PowerSeries K} {m e : ℕ} (he : e ≠ 0)
    (u : ∃ w, IsUnit w ∧ c = X^m * w) :
    ∃ w, IsUnit w ∧ expand e he c = X^(m*e) * w := by
  obtain ⟨w,b,rfl⟩ := u
  exact ⟨_,b.map (expand e he),by rw [map_mul,map_pow,expand_X,← pow_mul,mul_comm e m]⟩
end

end
end EPI.FastChain.Plumbing
