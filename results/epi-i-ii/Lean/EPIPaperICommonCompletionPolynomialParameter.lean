import EPIPaperICommonCompletionEqualValues

/-! I, §7.1. Taylor expansion yields a formal parameter, preserved by open immersions. -/

namespace EPI.FastChain.Completion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K] {R Z Y : Scheme.{u}}

section
/-! I, §7.1. Polynomial coordinates supply all one-branch jets. -/
open Polynomial

theorem atPoint_zero (a : K) (p : K[X]) :
    PowerSeries.constantCoeff (atPoint a p) = eval a p :=
  (constantCoeff_coe (taylor a p)).trans (taylor_coeff_zero a p)

theorem taylor_jet (a : K) : OneJet (RingHom.ker (evalRingHom a)) (atPoint a) := by
  constructor
  · intro n p
    rw [ker_evalRingHom,Ideal.span_singleton_pow,Ideal.mem_span_singleton,
      ← map_dvd_iff (taylorEquiv a),map_pow]
    change (taylor a (X-Polynomial.C a))^n ∣ taylor a p ↔
      (PowerSeries.X : PowerSeries K)^n ∣ ((taylor a p : Polynomial K) : PowerSeries K)
    rw [taylor_X_sub_C,X_pow_dvd_iff,PowerSeries.X_pow_dvd_iff]
    simp only [coeff_coe]
  intro n x
  obtain ⟨p,hp⟩ := (taylorEquiv a).surjective (PowerSeries.trunc n x)
  refine ⟨p,Eq.symm (equal_iff.mpr ?_)⟩
  change PowerSeries.X^n ∣ x - ((taylorEquiv a p : K[X]) : PowerSeries K)
  rw [hp]
  exact PowerSeries.X_pow_dvd_sub_trunc n x
end

section
/-! I, §7.1. A completed parameter on an open curve chart. -/
variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

theorem OnJets.of_bijective (l : A →+* B) (v : Function.Bijective l) :
    OnJets (maximalIdeal A) (maximalIdeal B) l := by
  have e := map_maximalIdeal_of_surjective l v.2
  refine ⟨e,fun n a => ?_,fun n b => ?_⟩
  · rw [← e,← Ideal.map_pow,Ideal.mem_map_iff_of_surjective l v.2]
    exact ⟨fun ⟨x,hx,ex⟩ => (v.1 ex) ▸ hx,fun ha => ⟨a,ha,rfl⟩⟩
  obtain ⟨a,rfl⟩ := v.2 b
  exact ⟨a,rfl⟩

abbrev parameter (f : Spec (.of (PowerSeries K)) ⟶ R) :=
  OneJet (maximalIdeal _) (Scheme.stalkClosedPointTo f).hom

theorem parameter.open_image {f : Spec (.of (PowerSeries K)) ⟶ R}
    (h : parameter f) (j : R ⟶ Z) [IsOpenImmersion j] :
    parameter (f ≫ j) := by
  unfold parameter
  rw [Scheme.stalkClosedPointTo_comp]
  exact h.back (OnJets.of_bijective _ (ConcreteCategory.bijective_of_isIso (j.stalkMap _)))
    (fun _ => rfl)
end

section
/-! I, §7.1. From a polynomial parameter to an arc through the closed point. -/
variable {A : Type u} [CommRing A] {I : Ideal A} {u : A →+* PowerSeries K}

theorem OneJet.center (h : OneJet I u) :
    (PrimeSpectrum.comap u (closedPoint (PowerSeries K))).asIdeal = I := by
  ext a
  change ¬ IsUnit (u a) ↔ a ∈ I
  rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not,h.zero]

theorem OneJet.toSpec [I.IsMaximal] (h : OneJet I u) :
    parameter (Spec.map (CommRingCat.ofHom u)) := by
  let x := PrimeSpectrum.comap u (closedPoint (PowerSeries K))
  let S := (Spec.structureSheaf A).presheaf.stalk x
  have e : x.asIdeal = I := h.center
  subst I
  have : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S x.asIdeal
  apply h.forward (at_maximal x.asIdeal S)
  intro a
  change Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom u))
    ((Spec (.of A)).presheaf.germ ⊤ _ trivial ((Scheme.ΓSpecIso (.of A)).inv a)) = _
  erw [← ConcreteCategory.comp_apply,Scheme.germ_stalkClosedPointTo_Spec,
    ← ConcreteCategory.comp_apply,Iso.inv_hom_id_assoc]
  rfl
end

end
end EPI.FastChain.Completion
