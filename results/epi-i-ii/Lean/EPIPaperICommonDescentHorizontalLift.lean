import EPIPaperICommonDescentIndependentCharacters
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! I, §7.2. Lift sections across the contraction over the original trait and retain the two completed graph coordinates. -/

namespace EPI.FastChain.Descent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K] {R Z Y : Scheme.{u}}
open Scheme.IdealSheafData Specialization
variable {i : Z ⟶ Y} {π : Y ⟶ Spec (.of (PowerSeries K))} {b : Z ⟶ Spec (.of K)}
open Plumbing

section
/-! I, §7.2. The geometric comparison lifts points over the fraction field. -/
open CategoryTheory.Limits
variable {X C T S F : Scheme.{u}} {c : X ⟶ Y} {p : Y ⟶ S} {g : C ⟶ X}
  {h : C ⟶ F} {a : F ⟶ S}

/-- If the comparison is an isomorphism on a geometric fibre, it lifts
each point on the underlying fibre. Descent is only needed over a field. -/
theorem lift_geometric (q : IsPullback g h (c ≫ p) a)
    (r : IsPullback (g ≫ c) h p a) (l : T ⟶ Y)
    (e : F ⟶ T) [Surjective e] [Flat e] [QuasiCompact e] (t : (e ≫ l) ≫ p = a) :
    ∃ f : T ⟶ X, f ≫ c = l := by
  let u := r.lift (e ≫ l) (𝟙 F) (t.trans (Category.id_comp _).symm)
  have w : (u ≫ g) ≫ c = 𝟙 F ≫ (e ≫ l) := by
    rw [Category.id_comp,Category.assoc]
    exact r.lift_fst _ _ _
  have d : IsPullback (u ≫ g) (𝟙 F) c (e ≫ l) := by
    refine IsPullback.mk' w (by intro W a b _ k; simpa only [Category.comp_id] using k) ?_
    intro W m b k
    have i : m ≫ c ≫ p = b ≫ a := by rw [← Category.assoc,k,Category.assoc,t]
    have j : q.lift m b i = b ≫ u := by
      apply r.hom_ext
      · rw [← Category.assoc,q.lift_fst,k,Category.assoc]
        exact congrArg (b ≫ ·) (r.lift_fst _ _ _).symm
      rw [q.lift_snd,Category.assoc,show u ≫ h = 𝟙 F from r.lift_snd _ _ _,Category.comp_id]
    exact ⟨b,by rw [← Category.assoc,← j,q.lift_fst],Category.comp_id _⟩
  have k : (u ≫ g) ≫ c = e ≫ l := w.trans (Category.id_comp _)
  let v := pullback.lift _ _ k
  have i : IsPullback v (𝟙 F) (pullback.snd c l) e := by
    apply IsPullback.of_right _ _ (IsPullback.of_hasPullback c l)
    · rw [show v ≫ pullback.fst c l = _ from pullback.lift_fst _ _ _]
      exact d
    rw [Category.id_comp]
    exact pullback.lift_snd _ _ _
  have : IsIso (pullback.snd c l) :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (P:=MorphismProperty.isomorphisms Scheme) (Q:=@Surjective ⊓ @Flat ⊓ @QuasiCompact)
      i.flip ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩ (inferInstanceAs (IsIso (𝟙 F)))
  exact ⟨inv (pullback.snd c l) ≫ pullback.fst c l,by
    rw [Category.assoc,pullback.condition,← Category.assoc,IsIso.inv_hom_id,Category.id_comp]⟩
end

section
/-! I, §7.2. Lift horizontal sections over the original discrete valuation ring. -/
open CategoryTheory.Limits
variable {X C T S F : Scheme.{u}} {c : X ⟶ Y} {p : Y ⟶ S} {g : C ⟶ X}
  {h : C ⟶ F} {a : F ⟶ S}

/-- On a proper comparison preserving the geometric generic fibre every
section of the coarser model lifts over the original trait itself. -/
theorem lift_section {L : Type u} [Field L] [Algebra (PowerSeries K) L]
    [IsFractionRing (PowerSeries K) L] [IsProper c]
    {a : F ⟶ Spec (.of (PowerSeries K))}
    (q : IsPullback g h (c ≫ π) a) (r : IsPullback (g ≫ c) h π a)
    (e : F ⟶ Spec (.of L)) [Surjective e] [Flat e] [QuasiCompact e]
    (u : e ≫ Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L)) = a)
    {σ : Spec (.of (PowerSeries K)) ⟶ Y} (w : σ ≫ π = 𝟙 _) :
    ∃ l : Spec (.of (PowerSeries K)) ⟶ X, l ≫ c = σ ∧ l ≫ c ≫ π = 𝟙 _ := by
  let v := Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))
  obtain ⟨f,k⟩ := lift_geometric q r (v ≫ σ) e (by
    rw [Category.assoc,Category.assoc,w,Category.comp_id]; exact u)
  have d : (ValuativeCriterion.Existence ⊓ @QuasiCompact) c := by
    rw [← UniversallyClosed.eq_valuativeCriterion]
    infer_instance
  let z : ValuativeCommSq c := ⟨PowerSeries K,L,f,σ,⟨k⟩⟩
  have : z.commSq.HasLift := d.1 z
  have E : z.commSq.lift ≫ c = σ := z.commSq.fac_right
  exact ⟨_,E,by rw [← Category.assoc,E,w]⟩
end

section
/-! I, §7.2. Retain the actual completed evaluation at a coarse graph. -/
variable {σ : Spec (.of (PowerSeries K)) ⟶ Y}
    {x : Z} [IsClosedImmersion i] [IsSeparated π]
variable [IsLocallyNoetherian Z] [IsLocallyNoetherian Y] [Flat π]
    {f g : Spec (.of (PowerSeries K)) ⟶ Z} {t : Completion.PairedAt x f g}
    {m j d : ℕ} {ξ : K}
    {l : Lift i π t} (s : Uniformization (localBase π (i x)) (specializeAt i t) l.u l.v m)
    (h : IsPrimitiveRoot ξ m)

/-- A coarse graph with a specified homomorphism of completed local rings. -/
structure Located {l : Lift i π t}
    (s : Uniformization (localBase π (i x)) (specializeAt i t) l.u l.v m)
    (h : IsPrimitiveRoot ξ m) (j : ℕ) where
  σ : Spec (.of (PowerSeries K)) ⟶ Y
  base : σ ≫ π = 𝟙 _
  hits : σ (closedPoint (PowerSeries K)) = i x
  w : Graph s h j (m-j)
  eval : ∀ z, Completion.pull σ hits z =
    w.ρ (algebraMap _ (formalRing (Y.presheaf.stalk (i x))) z)

omit [IsSeparated π] in
theorem located (B : IsPullback i b π (Completion.center K))
    (a₀ : f ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (a₁ : g ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (a : 0 < j) (v : j < m) : Nonempty (Located s h j) := by
  obtain ⟨p⟩ := l.presented a₀ a₁ B
  have c := actual_cut t a₀ B
  obtain ⟨w⟩ := graph_point s h c p l.product (Nat.add_sub_of_le v.le) a (Nat.sub_pos_of_lt v)
  let ρ := w.ρ.comp (algebraMap (Y.presheaf.stalk (i x)) (formalRing (Y.presheaf.stalk (i x))))
  have t : Function.Surjective ρ := fun z => ⟨atBase π _ z,w.base z⟩
  have : IsLocalHom ρ := IsLocalHom.of_surjective ρ t
  obtain ⟨e,u⟩ := graph_section (ρ:=ρ) (π:=π) w.base
  exact ⟨⟨_,e,u,w,fun z => DFunLike.congr_fun (pull_eq ρ u) z⟩⟩
end

end
end EPI.FastChain.Descent
