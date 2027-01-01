import EPIActualClosedFlagWeightedPair
import EPIPaperICobleWeightedSuccessorFromZeroVector

/-! On an actual affine open of the given closed flag E→S→Y, the
regular weighted pair quotient is precisely the structure ring on
the literal preimage affine E. Each original coefficient maps by
the composite of actual closed maps, so successive weight symbols
are actual local sections of O_E in their chosen frames. -/
noncomputable section
namespace EPI.ActualClosedFlagWeightedCoefficient
open AlgebraicGeometry CategoryTheory Opposite Scheme.IdealSheafData
open EPI.ActualRegularPrincipalPullback EPI.ActualClosedFlagWeightedPair
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open EPIPaperI.CobleWeightedActualCoefficientClasses
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_closed_flag_pair_residue_ring
    {Y S E : Scheme.{u}} (j : S ⟶ Y) [IsClosedImmersion j]
    (p : E ⟶ S) [IsClosedImmersion p] (J : Y.IdealSheafData)
    (A : Y.affineOpens) (u v : Γ(Y,A.val))
    (hu : J.ideal A = Ideal.span (Set.singleton u))
    (hv : j.ker.ideal A = Ideal.span (Set.singleton v))
    (hOwn : (J.comap j).ideal (actual_closed_affine_preimage j A) =
      p.ker.ideal (actual_closed_affine_preimage j A)) :
    ∃ e : (Γ(Y,A.val) ⧸ pairIdeal u v) ≃+* Γ(E,p ⁻¹ᵁ (j ⁻¹ᵁ A.val)),
      ∀ a : Γ(Y,A.val), e (Ideal.Quotient.mk (pairIdeal u v) a) =
        p.app (j ⁻¹ᵁ A.val) (j.app A.val a) := by
  let B := actual_closed_affine_preimage j A
  let g := (j.app A.val).hom
  let f := (p.app B.val).hom
  let z := f.comp g
  have hg : Function.Surjective g := j.app_surjective A.val A.property
  have hf : Function.Surjective f := p.app_surjective B.val B.property
  have hgK : g.ker = Ideal.span (Set.singleton v) := (j.ker_apply A).symm.trans hv
  have hfK : f.ker = (J.comap j).ideal B := (p.ker_apply B).symm.trans hOwn.symm
  have hMap : (Ideal.span (Set.singleton u)).map g = f.ker := by
    have h := actual_ideal_comap_on_smaller_affine j J A B le_rfl
    have h' : (j.appLE A.val B.val le_rfl).hom = g :=
      congrArg CommRingCat.Hom.hom (j.app_eq_appLE (U := A.val)).symm
    rw [h'] at h
    exact (congrArg (Ideal.map g) hu.symm).trans (h.symm.trans hfK.symm)
  have hk : z.ker = pairIdeal u v := by
    calc
      z.ker = f.ker.comap g := (RingHom.comap_ker f g).symm
      _ = ((Ideal.span (Set.singleton u)).map g).comap g :=
        congrArg (Ideal.comap g) hMap.symm
      _ = Ideal.span (Set.singleton u) ⊔ g.ker :=
        Ideal.comap_map_of_surjective' g hg _
      _ = pairIdeal u v := congrArg (fun I => Ideal.span (Set.singleton u) ⊔ I) hgK
  let e₀ := Ideal.quotEquivOfEq hk.symm
  have hz : Function.Surjective z := by
    intro b
    obtain ⟨c,hc⟩ := hf b
    obtain ⟨a,ha⟩ := hg c
    exact ⟨a,(congrArg f ha).trans hc⟩
  let e₁ := z.quotientKerEquivOfSurjective hz
  refine ⟨e₀.trans e₁,fun a => ?_⟩
  exact (congrArg e₁ (Ideal.quotEquivOfEq_mk hk.symm a)).trans
    (RingHom.quotientKerEquivOfSurjective_apply_mk (f := z) hz a)

theorem actual_closed_flag_weighted_coefficients_as_unique_section_vector
    {Y S E : Scheme.{u}} (j : S ⟶ Y) [IsClosedImmersion j]
    (p : E ⟶ S) [IsClosedImmersion p] (J : Y.IdealSheafData)
    (A : Y.affineOpens) (u v : Γ(Y,A.val))
    (hu : J.ideal A = Ideal.span (Set.singleton u))
    (hv : j.ker.ideal A = Ideal.span (Set.singleton v)) (hvReg : IsRegular v)
    (huReg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span (Set.singleton v)) u))
    (hOwn : (J.comap j).ideal (actual_closed_affine_preimage j A) =
      p.ker.ideal (actual_closed_affine_preimage j A)) :
    ∃ e : (Γ(Y,A.val) ⧸ pairIdeal u v) ≃+* Γ(E,p ⁻¹ᵁ (j ⁻¹ᵁ A.val)),
      (∀ a : Γ(Y,A.val), e (Ideal.Quotient.mk (pairIdeal u v) a) =
        p.app (j ⁻¹ᵁ A.val) (j.app A.val a)) ∧
      (∀ (l : ℕ) (w : Γ(Y,A.val)), w ∈ weightIdeal u v l →
        ∃! c : Fin (l/2+1) → Γ(E,p ⁻¹ᵁ (j ⁻¹ᵁ A.val)),
          ∃ b : ℕ → Γ(Y,A.val),
            w - homogeneousWeightLift u v l b ∈ weightIdeal u v (l+1) ∧
            c = fun m => e (Ideal.Quotient.mk (pairIdeal u v) (b m.val))) ∧
      (∀ (l : ℕ) (w : Γ(Y,A.val)) (b : ℕ → Γ(Y,A.val)),
        w - homogeneousWeightLift u v l b ∈ weightIdeal u v (l+1) →
        (w ∈ weightIdeal u v (l+1) ↔
          ∀ m : Fin (l/2+1), e (Ideal.Quotient.mk (pairIdeal u v) (b m.val)) = 0)) := by
  obtain ⟨e,he⟩ := actual_closed_flag_pair_residue_ring j p J A u v hu hv hOwn
  refine ⟨e,he,?_,?_⟩
  · intro l w hw
    obtain ⟨c,hc,huniq⟩ := actual_weighted_native_coefficients_exist_unique u v hvReg.left huReg l w hw
    refine ⟨fun m => e (c m),?_,?_⟩
    · obtain ⟨b,hb,rfl⟩ := hc
      exact ⟨b,hb,rfl⟩
    · rintro z ⟨b,hb,rfl⟩
      funext m
      exact congrArg (fun a => e (a m)) (huniq _ ⟨b,hb,rfl⟩)
  · intro l w b hb
    refine (mem_next_weight_iff_residue_vector_zero u v hvReg.left huReg l w b hb).trans ?_
    constructor
    · intro hz m
      rw [hz m,map_zero]
    · intro hz m
      apply e.injective
      exact (hz m).trans (map_zero e).symm

end EPI.ActualClosedFlagWeightedCoefficient
