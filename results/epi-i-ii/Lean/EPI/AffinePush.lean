import EPI.ReesCoefficient

/-! A global coefficient test computes the actual ideal-sheaf pushforward
to an affine base. This uses the affine kernel description, as in the
one-mark EPIOneMarkedReesActualIdealPushforward. -/
namespace EPI.ChartExtension
open AlgebraicGeometry CategoryTheory BiranII
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {A : Type u} [CommRing A]

def baseIdeal (J : Ideal A) : (Spec (.of A)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)

section
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (J : Ideal A)
  (F : X.IdealSheafData) (a : A →+* Γ(X, ⊤))
  (ha : a = f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)
  (h : ∀ x, a x ∈ F.sections ⊤ ↔ x ∈ J)
include ha h

theorem affine_kernel :
    RingHom.ker (F.subschemeι ≫ f).appTop.hom =
      J.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom := by
  let g := (Scheme.ΓSpecIso (CommRingCat.of A)).inv
  have hg : Function.Bijective g.hom := ConcreteCategory.bijective_of_isIso g
  rw [Scheme.Hom.comp_appTop]
  ext s
  obtain ⟨t,rfl⟩ := hg.2 s
  change (f.appTop.hom.comp g.hom) t ∈ F.sections ⊤ ↔ g.hom t ∈ J.map g.hom
  rw [← ha,h]
  constructor
  · exact Ideal.mem_map_of_mem _
  · intro ht
    obtain ⟨u,hu,he⟩ := (Ideal.mem_map_iff_of_surjective g.hom hg.2).mp ht
    exact (hg.1 he) ▸ hu

theorem affine_push : F.map f = baseIdeal J := by
  unfold Scheme.IdealSheafData.map baseIdeal
  rw [Scheme.ker_of_isAffine,affine_kernel f J F a ha h]

end

theorem weighted_push (I J : Ideal A)
    (h : ∀ f : A, coefficient I f ∈ (weighted I J).sections ⊤ ↔ f ∈ J) :
    (weighted I J).map (reesProjToBaseSpec I) = baseIdeal J :=
  affine_push (reesProjToBaseSpec I) J (weighted I J) (coefficient I) (coefficient_spec I) h

theorem weighted_prod {ι : Type*} [Fintype ι] (I : Ideal A) (J : ι → Ideal A) (n : ι → ℕ) :
    weighted I (∏ i, J i ^ n i) = ∏ i, weighted I (J i) ^ n i := by
  unfold weighted schemeExtendedIdeal
  have e : (∏ i, J i ^ n i).map (coefficient I) =
      ∏ i, (J i ^ n i).map (coefficient I) :=
    map_prod (Ideal.mapHom (coefficient I)) (fun i => J i ^ n i) Finset.univ
  rw [e,Scheme.IdealSheafData.ofIdealTop_prod]
  simp only [Ideal.map_pow,Scheme.IdealSheafData.ofIdealTop_pow]

end
end EPI.ChartExtension
