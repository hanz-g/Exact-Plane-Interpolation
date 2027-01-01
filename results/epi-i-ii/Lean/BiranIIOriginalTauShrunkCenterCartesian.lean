import BiranIIOriginalNativeTauShrunkCenter
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The original localized marked center commutes scheme-theoretically
with the physical central τ cut, using the same D and the same q. -/
namespace BiranII.OriginalTauShrunkCenterCartesian

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalTauLocalizedMarkedKernel BiranII.OriginalTauLocalizedMarkTransport
open BiranII.OriginalTauLocalizedOrderedCenter BiranII.OriginalNativeTauShrunkCenter
open scoped BigOperators

set_option autoImplicit false

noncomputable section
universe u v

private def inducedQuotientMap {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (I : Ideal A) (J : Ideal B) (h : I.map f = J) :
    (A ⧸ I) →+* (B ⧸ J) :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp f) (by
    intro a ha
    change Ideal.Quotient.mk J (f a) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← h]
    exact Ideal.mem_map_of_mem f ha)

private theorem inducedQuotientMap_comp_mk {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (I : Ideal A) (J : Ideal B) (h : I.map f = J) :
    (inducedQuotientMap f I J h).comp (Ideal.Quotient.mk I) = (Ideal.Quotient.mk J).comp f :=
  Ideal.Quotient.lift_comp_mk _ _ _

private theorem quotient_map_isPushout {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (I : Ideal A) (J : Ideal B) (h : I.map f = J) :
    IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom (Ideal.Quotient.mk I))
      (CommRingCat.ofHom (Ideal.Quotient.mk J)) (CommRingCat.ofHom (inducedQuotientMap f I J h)) := by
  let A' := CommRingCat.of A
  let B' := CommRingCat.of B
  let C := CommRingCat.of (A ⧸ I)
  let P := CommRingCat.of (B ⧸ J)
  let f' : A' ⟶ B' := CommRingCat.ofHom f
  let i : A' ⟶ C := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let j : B' ⟶ P := CommRingCat.ofHom (Ideal.Quotient.mk J)
  let g : C ⟶ P := CommRingCat.ofHom (inducedQuotientMap f I J h)
  have hw : f' ≫ j = i ≫ g :=
    CommRingCat.hom_ext (inducedQuotientMap_comp_mk f I J h).symm
  refine { w := hw, isColimit' := ⟨?_⟩ }
  refine PushoutCocone.isColimitAux' (PushoutCocone.mk j g hw) ?_
  intro s
  have hs (a : A) : s.inl.hom (f a) = s.inr.hom (Ideal.Quotient.mk I a) :=
    congrArg (fun t : A' ⟶ s.pt => t.hom a) s.condition
  have hz : J ≤ RingHom.ker s.inl.hom := by
    rw [← h]
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change s.inl.hom (f a) = 0
    exact (hs a).trans ((congrArg s.inr.hom
      (Ideal.Quotient.eq_zero_iff_mem.mpr ha)).trans (map_zero s.inr.hom))
  let p : B ⧸ J →+* s.pt := Ideal.Quotient.lift J s.inl.hom (fun _ hb => RingHom.mem_ker.mp (hz hb))
  let d : P ⟶ s.pt := CommRingCat.ofHom p
  have hdL : j ≫ d = s.inl := by
    apply CommRingCat.hom_ext
    change p.comp (Ideal.Quotient.mk J) = s.inl.hom
    exact Ideal.Quotient.lift_comp_mk _ _ _
  have hdR : g ≫ d = s.inr := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    have hI : Function.Surjective i.hom := Ideal.Quotient.mk_surjective
    intro x
    obtain ⟨a, rfl⟩ := hI x
    change p (g.hom (i.hom a)) = s.inr.hom (Ideal.Quotient.mk I a)
    have e : g.hom (i.hom a) = j.hom (f a) :=
      (congrArg (fun t : A' ⟶ P => t.hom a) hw).symm
    have hr : p (j.hom (f a)) = s.inl.hom (f a) :=
      congrArg (fun t : B' ⟶ s.pt => t.hom (f a)) hdL
    exact (congrArg p e).trans (hr.trans (hs a))
  refine ⟨d, hdL, hdR, ?_⟩
  intro e he _
  change j ≫ e = s.inl at he
  apply CommRingCat.hom_ext
  apply RingHom.ext
  have hJ : Function.Surjective j.hom := Ideal.Quotient.mk_surjective
  intro x
  obtain ⟨b, rfl⟩ := hJ x
  exact congrArg (fun t : B' ⟶ s.pt => t.hom b) (he.trans hdL.symm)

variable {R : Type u} [CommRing R] [IsDomain R] (τ : R) (hτ : τ ≠ 0) (D : R)
variable {ι : Type v} (q : ι → Fin 2 → R)

local notation "L" => actualTauLocalizedRing τ hτ D
local notation "L₀" => actualClosedTauLocalizedRing τ hτ D
local notation "kD" => actualLocalizedTauPhysicalCut τ hτ D

abbrev actualTotalTauShrunkCenterIdeal : Ideal L :=
  ⨅ i, RingHom.ker (actualLocalizedTauMarkEval τ hτ D (q i))

local notation "I" => actualTotalTauShrunkCenterIdeal τ hτ D q
local notation "J" => actualNativeTauShrunkCenterIdeal τ hτ D q

variable [Fintype ι]

theorem actual_tau_shrunk_center_ideal_map_cut
    (h : Pairwise fun i j => ∃ a : Fin 2, (q i a - q j a) ∣ D) :
    (I).map kD = J := by
  have hs : (↑(Finset.univ : Finset ι) : Set ι).Pairwise
      (fun i j => ∃ a : Fin 2, (q i a - q j a) ∣ D) := by
    intro i _ j _ hij
    exact h hij
  have hp := actual_localized_tau_roster_both_center_products τ hτ q D Finset.univ hs
  have e : I = ∏ i : ι, RingHom.ker (actualLocalizedTauMarkEval τ hτ D (q i)) := by
    simpa only [Finset.mem_univ, iInf_pos] using hp.1
  have e₀ : J = ∏ i : ι, RingHom.ker (actualLocalizedClosedTauMarkEval τ hτ D (q i)) := by
    simpa only [Finset.mem_univ, iInf_pos] using hp.2
  rw [e, e₀]
  exact actual_localized_tau_mark_product_map_cut τ hτ D Finset.univ q

def actualTauShrunkCenterCut
    (h : Pairwise fun i j => ∃ a : Fin 2, (q i a - q j a) ∣ D) : (L ⧸ I) →+* (L₀ ⧸ J) :=
  inducedQuotientMap kD I J (actual_tau_shrunk_center_ideal_map_cut τ hτ D q h)

theorem actual_tau_shrunk_center_cut_on_quotient
    (h : Pairwise fun i j => ∃ a : Fin 2, (q i a - q j a) ∣ D) :
    (actualTauShrunkCenterCut τ hτ D q h).comp (Ideal.Quotient.mk I) =
      (Ideal.Quotient.mk J).comp kD :=
  inducedQuotientMap_comp_mk _ _ _ (actual_tau_shrunk_center_ideal_map_cut τ hτ D q h)

theorem actual_tau_shrunk_center_ring_pushout
    (h : Pairwise fun i j => ∃ a : Fin 2, (q i a - q j a) ∣ D) :
    IsPushout (CommRingCat.ofHom kD) (CommRingCat.ofHom (Ideal.Quotient.mk I))
      (CommRingCat.ofHom (Ideal.Quotient.mk J)) (CommRingCat.ofHom (actualTauShrunkCenterCut τ hτ D q h)) :=
  quotient_map_isPushout kD I J (actual_tau_shrunk_center_ideal_map_cut τ hτ D q h)

theorem actual_tau_shrunk_center_isPullback
    (h : Pairwise fun i j => ∃ a : Fin 2, (q i a - q j a) ∣ D) :
    IsPullback (actualNativeTauShrunkCenterι τ hτ D q)
      (Spec.map (CommRingCat.ofHom (actualTauShrunkCenterCut τ hτ D q h)))
      (Spec.map (CommRingCat.ofHom kD)) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (actual_tau_shrunk_center_ring_pushout τ hτ D q h)

end
end BiranII.OriginalTauShrunkCenterCartesian
