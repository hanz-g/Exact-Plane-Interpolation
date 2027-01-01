import EPIPaperICommonPlumbingClosedFibre

/-! I, §7.1. The principal kernel of the actual stalk map and the coefficient-field compatibility. -/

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
/-! I, §7.1. The actual central fibre is cut in each stalk by the base power series parameter. -/
open BiranII.NativeFormalClosedFibreAffine

def atBase {S : Type u} [CommRing S] (a : Y ⟶ Spec (.of S)) (y : Y) :
    S →+* Y.presheaf.stalk y :=
  ((Scheme.ΓSpecIso (.of S)).inv ≫ a.appTop ≫ Y.presheaf.germ ⊤ y trivial).hom

theorem special_ideal (q : IsPullback i b π (Completion.center K))
    (U : Y.affineOpens) :
    i.ker.ideal U = Ideal.span {(Y.presheaf.map U.val.leTop.op
      (π.appTop ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv PowerSeries.X)))} := by
  let : Y.Over (Spec (.of (PowerSeries K))) := ⟨π⟩
  have : IsClosedImmersion (Completion.center K) :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  have e : i.ker = (Limits.pullback.fst π (Completion.center K)).ker := by
    rw [ker_eq_comap_of_isPullback _ q,ker_eq_comap_of_isPullback _ (IsPullback.of_hasPullback _ _)]
  rw [e]
  exact actual_native_DVR_closed_fibre_ideal K U

theorem stalk_kernel (q : IsPullback i b π (Completion.center K)) (x : Z) (a : Y.presheaf.stalk (i x)) :
    i.stalkMap x a = 0 ↔ atBase π (i x) PowerSeries.X ∣ a := by
  have : IsClosedImmersion (Completion.center K) :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  have : IsClosedImmersion i := MorphismProperty.of_isPullback q.flip inferInstance
  obtain ⟨U,h,u,_⟩ := exists_isAffineOpen_mem_and_subset
    (show i x ∈ (⊤ : Y.Opens) from trivial)
  change a ∈ RingHom.ker (i.stalkMap x).hom ↔ _
  rw [i.ker_stalkMap_of_isClosedImmersion,i.ker.stalkIdeal_eq_map ⟨U,h⟩ _ u,
    special_ideal q,Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
  change Y.presheaf.germ U _ u (Y.presheaf.map U.leTop.op _) ∣ _ ↔ _
  rw [← ConcreteCategory.comp_apply,TopCat.Presheaf.germ_res]
  rfl
end

section
/-! I, §7.1. Pulling a base power series to a closed stalk takes its constant coefficient. -/
variable {S T : Type u} [CommRing S] [CommRing T]

theorem atBase_comp (g : Z ⟶ Y) (v : Y ⟶ Spec (.of S)) (x : Z) (a : S) :
    g.stalkMap x (atBase v (g x) a) = atBase (g ≫ v) x a := by
  change g.stalkMap x (Y.presheaf.germ ⊤ _ trivial (v.appTop _)) =
    Z.presheaf.germ ⊤ _ trivial ((g ≫ v).appTop _)
  rw [Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply]
  exact g.germ_stalkMap_apply ⊤ x trivial _

theorem atBase_map (v : Y ⟶ Spec (.of S)) (r : T →+* S) (y : Y) (a : T) :
    atBase (v ≫ Spec.map (CommRingCat.ofHom r)) y a = atBase v y (r a) := by
  unfold atBase
  rw [Scheme.Hom.comp_appTop,← Category.assoc,← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality]
  rfl

theorem atBase_cut (q : IsPullback i b π (Completion.center K)) (x : Z)
    (a : PowerSeries K) :
    i.stalkMap x (atBase π (i x) a) = atBase b x (PowerSeries.constantCoeff a) := by
  rw [atBase_comp,q.w,Completion.center,atBase_map]
end

section
/-! I, §7.1. The scalar compatibility on the marked normalized branch. -/
variable {f g : Spec (.of (PowerSeries K)) ⟶ Z} {x : Z}

theorem pull_scalars (h : f (closedPoint (PowerSeries K)) = x)
    (e : f ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C)) (a : K) :
    Completion.pull f h (atBase b x a) = PowerSeries.C a := by
  subst x
  have v (j : Spec (.of (PowerSeries K)) ⟶ Spec (.of K))
      (d : j = Spec.map (CommRingCat.ofHom PowerSeries.C)) :
      Scheme.stalkClosedPointTo j ((Spec (.of K)).presheaf.germ ⊤ _ trivial
        ((Scheme.ΓSpecIso (.of K)).inv a)) = PowerSeries.C a := by
    subst j
    erw [← ConcreteCategory.comp_apply,Scheme.germ_stalkClosedPointTo_Spec,
      ← ConcreteCategory.comp_apply,Iso.inv_hom_id_assoc]
    rfl
  have t := v _ e
  rw [Scheme.stalkClosedPointTo_comp] at t
  exact (congrArg (Scheme.stalkClosedPointTo f)
    (b.germ_stalkMap_apply ⊤ (f (closedPoint (PowerSeries K))) trivial ((Scheme.ΓSpecIso (.of K)).inv a)).symm).trans t

theorem reads_scalar (t : Completion.PairedAt x f g)
    (e : f ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (q : IsPullback i b π (Completion.center K)) (a : K) :
    nodeBranch K 0 (t.equiv (algebraMap _ (formalRing (Z.presheaf.stalk x))
      (i.stalkMap x (atBase π (i x) (PowerSeries.C a))))) = PowerSeries.C a := by
  rw [atBase_cut q,PowerSeries.constantCoeff_C]
  exact (t.jets.reads _).1.trans (pull_scalars t.left e a)
end

end
end EPI.FastChain.Plumbing
