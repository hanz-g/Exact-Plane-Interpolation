import BiranIIOriginalTauShrunkCenterCartesian
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The exact finite center on the native total τ model extends to the
intersection of the actual marked kernels of a supplied selected affine
chart. The per-mark scheme pullbacks, not just commuting squares or
equality of residues, are the interface to the original étale geometry. -/
namespace BiranII.OriginalTauSelectedAffineCenter
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalPhysicalTauParameter BiranII.OriginalTauLocalizedMarkedKernel
open BiranII.OriginalTauLocalizedOrderedCenter BiranII.OriginalTauShrunkCenterCartesian
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u v

private theorem map_kernel_of_affine_ring_pushout
    {A B C P : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing P]
    (f : A →+* B) (e : A →+* C) (b : B →+* P) (g : C →+* P)
    (he : Function.Surjective e)
    (H : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom e)
      (CommRingCat.ofHom b) (CommRingCat.ofHom g)) :
    (RingHom.ker e).map f = RingHom.ker b := by
  let I : Ideal B := (RingHom.ker e).map f
  let Q := CommRingCat.of (B ⧸ I)
  let m : B →+* (B ⧸ I) := Ideal.Quotient.mk I
  have hcomm : b.comp f = g.comp e :=
    congrArg (fun z : CommRingCat.of A ⟶ CommRingCat.of P => z.hom) H.w
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change b (f x) = 0
    exact (RingHom.congr_fun hcomm x).trans
      ((congrArg g (RingHom.mem_ker.mp hx)).trans (map_zero g))
  · have hkm : RingHom.ker e ≤ RingHom.ker (m.comp f) := by
      intro x hx
      apply RingHom.mem_ker.mpr
      change m (f x) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f hx)
    let a : C →+* (B ⧸ I) := e.liftOfSurjective he ⟨m.comp f, hkm⟩
    have ha : a.comp e = m.comp f := e.liftOfSurjective_comp he ⟨m.comp f, hkm⟩
    have hw : CommRingCat.ofHom f ≫ CommRingCat.ofHom m =
        CommRingCat.ofHom e ≫ CommRingCat.ofHom a :=
      CommRingCat.hom_ext ha.symm
    obtain ⟨d, hd, _⟩ := H.exists_desc (CommRingCat.ofHom m) (CommRingCat.ofHom a) hw
    intro x hx
    have hd' : d.hom (b x) = m x :=
      congrArg (fun z : CommRingCat.of B ⟶ Q => z.hom x) hd
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hd'.symm.trans
      ((congrArg d.hom (RingHom.mem_ker.mp hx)).trans (map_zero d.hom)))

theorem map_mark_kernel_of_affine_scheme_pullback
    {A B C P : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing P]
    (f : A →+* B) (e : A →+* C) (b : B →+* P) (g : C →+* P)
    (he : Function.Surjective e)
    (H : IsPullback (Spec.map (CommRingCat.ofHom b)) (Spec.map (CommRingCat.ofHom g))
      (Spec.map (CommRingCat.ofHom f)) (Spec.map (CommRingCat.ofHom e))) :
    (RingHom.ker e).map f = RingHom.ker b := by
  have Ho : IsPullback (CommRingCat.ofHom b).op (CommRingCat.ofHom g).op
      (CommRingCat.ofHom f).op (CommRingCat.ofHom e).op :=
    IsPullback.of_map_of_faithful Scheme.Spec H
  exact map_kernel_of_affine_ring_pushout f e b g he Ho.flip.unop

variable {R : Type u} [CommRing R] [IsDomain R] (τ : R) (hτ : τ ≠ 0) (D : R)

local notation "A" => firstDNCActualTauChart τ hτ
local notation "L" => actualTauLocalizedRing τ hτ D
local notation "R_D" => Localization.Away D
local notation "E" => actualLocalizedTauMarkEval τ hτ D

theorem actual_localized_total_tau_mark_eval_surjective (q : Fin 2 → R) :
    Function.Surjective (E q) := by
  let c : R →+* A := originalActualTauParameterCoeff τ hτ
  let l : A →+* L := algebraMap A L
  let j : R →+* R_D := algebraMap R R_D
  let b : R_D →+* L := IsLocalization.Away.map R_D L c D
  have hb (r : R) : b (j r) = l (c r) := by
    unfold b IsLocalization.Away.map
    exact IsLocalization.map_eq _ _
  have ht : (E q).comp b = RingHom.id R_D := by
    apply IsLocalization.ringHom_ext (Submonoid.powers D)
    apply RingHom.ext
    intro r
    change E q (b (j r)) = j r
    rw [hb]
    exact (actual_localized_tau_mark_on_base τ hτ D q (c r)).trans
      (congrArg j (firstDNCMarkedTauChartEval_coeff τ hτ q r))
  intro x
  exact ⟨b x, RingHom.congr_fun ht x⟩

theorem actual_total_tau_center_on_selected_affine
    {ι : Type v} [Fintype ι] (q : ι → Fin 2 → R)
    {B : Type u} [CommRing B] {P : ι → Type u} [∀ i, CommRing (P i)]
    (f : L →+* B) (b : ∀ i, B →+* P i) (g : ∀ i, R_D →+* P i)
    (sep : Pairwise fun i j => ∃ a : Fin 2, (q i a - q j a) ∣ D)
    (H : ∀ i, IsPullback (Spec.map (CommRingCat.ofHom (b i)))
      (Spec.map (CommRingCat.ofHom (g i))) (Spec.map (CommRingCat.ofHom f))
      (Spec.map (CommRingCat.ofHom (E (q i))))) :
    (actualTotalTauShrunkCenterIdeal τ hτ D q).map f = ⨅ i, RingHom.ker (b i) := by
  have hk (i : ι) : (RingHom.ker (E (q i))).map f = RingHom.ker (b i) :=
    map_mark_kernel_of_affine_scheme_pullback f (E (q i)) (b i) (g i)
      (actual_localized_total_tau_mark_eval_surjective τ hτ D (q i)) (H i)
  have hs : (↑(Finset.univ : Finset ι) : Set ι).Pairwise
      (fun i j => ∃ a : Fin 2, (q i a - q j a) ∣ D) := by
    intro i _ j _ hij
    exact sep hij
  have hl : (⨅ i : ι, RingHom.ker (E (q i))) = ∏ i : ι, RingHom.ker (E (q i)) := by
    simpa only [Finset.mem_univ, iInf_pos] using
      (actual_localized_tau_roster_both_center_products τ hτ q D Finset.univ hs).1
  have hcop : Pairwise (fun i j => IsCoprime (RingHom.ker (b i)) (RingHom.ker (b j))) := by
    intro i j hij
    obtain ⟨a, ha⟩ := sep hij
    have hd := (actual_localized_tau_mark_kernels_coprime τ hτ q D i j a ha).map (Ideal.mapHom f)
    change IsCoprime ((RingHom.ker (E (q i))).map f)
      ((RingHom.ker (E (q j))).map f) at hd
    rw [hk i, hk j] at hd
    exact hd
  have hr :
      (∏ i ∈ (Finset.univ : Finset ι), RingHom.ker (b i)) =
        ⨅ i ∈ (Finset.univ : Finset ι), RingHom.ker (b i) := by
    apply Ideal.prod_eq_iInf_of_pairwise_isCoprime
    intro i _ j _ hij
    exact hcop hij
  have hr' : (∏ i : ι, RingHom.ker (b i)) = ⨅ i, RingHom.ker (b i) := by
    simpa only [Finset.mem_univ, iInf_pos] using hr
  change (⨅ i, RingHom.ker (E (q i))).map f = ⨅ i, RingHom.ker (b i)
  rw [hl]
  calc
    _ = ∏ i : ι, (RingHom.ker (E (q i))).map f :=
      map_prod (Ideal.mapHom f) (fun i => RingHom.ker (E (q i))) Finset.univ
    _ = ∏ i : ι, RingHom.ker (b i) := Finset.prod_congr rfl (fun i _ => hk i)
    _ = _ := hr'

end
end BiranII.OriginalTauSelectedAffineCenter
