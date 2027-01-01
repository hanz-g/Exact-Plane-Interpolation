import EPIPaperICommonPlumbingRamification
import EPIPaperICommonPlumbingFiniteExtension

/-! I, §7.1. On the geometric generic fibre the marked ideal is the very same one after ramification. -/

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
/-! I, §7.1. Finite flat power change preserves the geometric generic fibre over the same field. -/
open Thickness (fromPoint at_self at_comp at_local)
variable {x : Z} {j : Z ⟶ R} {π' : R ⟶ Spec (.of (PowerSeries K))}
  {w : R ⟶ Y} {e : ℕ}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
variable {σ : Spec (.of (PowerSeries K)) ⟶ Y} {he : e ≠ 0}
variable {F L : Type u} [Field F] [Field L] [Algebra (PowerSeries K) L]
    [IsFractionRing (PowerSeries K) L] {V T : Scheme.{u}} {d : V ⟶ Spec (.of F)} {r : V ⟶ Y}
    {g : T ⟶ R} {a : T ⟶ Spec (.of L)}

theorem finite_disk (K : Type u) [Field K] (he : e ≠ 0) :
    IsFinite (powerBase K he) ∧ Flat (powerBase K he) :=
  ⟨(IsFinite.SpecMap_iff _).mpr (finite_flat_power K he).1,
    Flat.SpecMap_iff.mpr (finite_flat_power K he).2⟩

/-- The geometric generic fibre and its marked map through any chosen
generic fibre after power base change. -/
theorem fixed_generic [IsAlgClosed F] {f : PowerSeries K →+* F} (hf : Function.Injective f)
    (x : IsPullback w π' π (powerBase K he)) (u : IsPullback r d π (Spec.map (CommRingCat.ofHom f)))
    (q : IsPullback g a π' (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L)))) :
    ∃ (_t : Algebra L F) (n : V ⟶ T),
      IsPullback n d a (Spec.map (CommRingCat.ofHom (algebraMap L F))) ∧ n ≫ g ≫ w = r := by
  obtain ⟨b,z⟩ := fraction_lift (L:=L) he f hf
  let : Algebra L F := b.toAlgebra
  have c : (Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))) ≫ powerBase K he =
      Spec.map (CommRingCat.ofHom f) := by
    rw [powerBase,← Spec.map_comp,← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext z)
  rw [← c,Category.assoc] at u
  exact ⟨inferInstance,_,u.of_right' (q.paste_horiz x),IsPullback.lift_fst _ _ _ _⟩
end

section
/-! I, §7.1. The geometric generic marking agrees as an ideal after both changes of field. -/
open Thickness (fromPoint at_self at_comp at_local)
variable {x : Z} {j : Z ⟶ R} {π' : R ⟶ Spec (.of (PowerSeries K))}
  {w : R ⟶ Y} {e : ℕ}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
variable {σ : Spec (.of (PowerSeries K)) ⟶ Y} {he : e ≠ 0}
variable {F L : Type u} [Field F] [Field L] [Algebra (PowerSeries K) L]
    [IsFractionRing (PowerSeries K) L] {V T : Scheme.{u}} {d : V ⟶ Spec (.of F)} {r : V ⟶ Y}
    {g : T ⟶ R} {a : T ⟶ Spec (.of L)}

theorem finite_change (x : IsPullback w π' π (powerBase K he)) :
    IsFinite w ∧ Flat w := by
  have h := finite_disk K he
  exact ⟨MorphismProperty.of_isPullback x.flip h.1,MorphismProperty.of_isPullback x.flip h.2⟩

theorem marked_generic [IsAlgClosed F] {f : PowerSeries K →+* F} (hf : Function.Injective f)
    (x : IsPullback w π' π (powerBase K he)) (u : IsPullback r d π (Spec.map (CommRingCat.ofHom f)))
    (q : IsPullback g a π' (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    {τ : Spec (.of (PowerSeries K)) ⟶ R} (s : τ.ker = σ.ker.comap w) :
    ∃ (_t : Algebra L F) (n : V ⟶ T),
      IsPullback n d a (Spec.map (CommRingCat.ofHom (algebraMap L F))) ∧
      n ≫ g ≫ w = r ∧ (τ.ker.comap g).comap n = σ.ker.comap r := by
  obtain ⟨t,n,h,v⟩ := fixed_generic hf x u q
  exact ⟨t,n,h,v,by rw [s,← comap_comp,← comap_comp,Category.assoc,v]⟩
end

end
end EPI.FastChain.Plumbing
