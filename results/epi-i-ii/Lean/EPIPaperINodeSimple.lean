import EPIPaperINodeSummand

/-! The stalk of the scheme-theoretic intersection at each contact is the ground field, with evaluation as the isomorphism. -/
namespace EPI.Incidence.Coble.SpecialNode
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Image Bridge EPI.Leading
variable {K : Type*} [Field K] {m : ℕ} {z : Fin 2 → K} {S : Expansion K m}

open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.Splice
variable {f g : Bin K}

attribute [local instance] RingHom.ker_isPrime

theorem extract_stalk {R : Type*} [CommRing R] (ρ : R →+* K) (ι : K →+* R)
    (s : ∀ a, ρ (ι a) = a) (d : R) (e : ρ d = 1)
    (p : ∀ r, d * r = d * ι (ρ r)) :
    ∃ E : Localization.AtPrime ρ.ker ≃+* K,
      ∀ r, E (algebraMap _ _ r) = ρ r := by
  let L := Localization.AtPrime ρ.ker
  have n (t : ρ.ker.primeCompl) : IsUnit (ρ t.val) :=
    isUnit_iff_ne_zero.mpr (fun v => t.property (RingHom.mem_ker.mpr v))
  let F : L →+* K := IsLocalization.lift n
  let G : K →+* L := (algebraMap R L).comp ι
  have a : F.comp G = RingHom.id _ := by
    ext x
    exact (IsLocalization.lift_eq (S:=L) n (ι x)).trans (s x)
  have b : G.comp F = RingHom.id _ := by
    apply IsLocalization.ringHom_ext ρ.ker.primeCompl
    ext x
    change algebraMap R L (ι (IsLocalization.lift n (algebraMap R L x))) = algebraMap R L x
    rw [IsLocalization.lift_eq,IsLocalization.eq_iff_exists ρ.ker.primeCompl]
    exact ⟨⟨d,fun k => one_ne_zero (e.symm.trans (RingHom.mem_ker.mp k))⟩,(p x).symm⟩
  exact ⟨RingEquiv.ofRingHom F G a b,IsLocalization.lift_eq n⟩

theorem simple_stalk (h : NodeLocal.Contact z f g) :
    ∃ ρ : SliceRing f g →+* K, ρ.comp (push f g) = eval z ∧
    ∃ E : Localization.AtPrime ρ.ker ≃+* K, ∀ r, E (algebraMap _ _ r) = ρ r := by
  obtain ⟨ρ,p,d,a,_⟩ := split_off h
  refine ⟨ρ,p,extract_stalk ρ ((push f g).comp C) (fun x => ?_) d a.1 a.2⟩
  change (ρ.comp (push f g)) (C x) = x
  rw [p,eval_C]

end
end EPI.Incidence.Coble.SpecialNode
