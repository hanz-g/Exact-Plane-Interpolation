import EPIPaperICommonNormalProductDegree093

/-! Paper I, Section 2. Use pointed polarized lines to detect the product square over all residue fields. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass projectiveLine)
open TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X Y T S : Scheme.{u}}

section
/-! An actual morphism between polarized line fibres is an isomorphism. -/
variable {A B : Over S} (f : A ⟶ B) (r : Spec (.of K) ⟶ S)

/-- A polarized projective line over a specified field-valued point.
The vertical map to the ambient scheme is part of the witness. -/
def PolarLine (p : X ⟶ S) (L : LineBundleClass X) (r : Spec (.of K) ⟶ S) : Prop :=
  ∃ i : projectiveLine K ⟶ X,
    IsPullback i (projectiveLine K ↘ Spec (.of K)) p r ∧
    LineBundleClass.pullback i L = projectiveLine.twistingSheafClass K 1

theorem iso_on_lines (L : LineBundleClass B.left)
    (a : PolarLine A.hom (LineBundleClass.pullback f.left L) r) (b : PolarLine B.hom L r) :
    IsIso ((Over.pullback r).map f).left := by
  obtain ⟨i,h,u⟩ := a
  obtain ⟨j,k,v⟩ := b
  let m := ((Over.pullback r).map f).left
  let g : projectiveLine K ⟶ projectiveLine K := h.isoPullback.hom ≫ m ≫ k.isoPullback.inv
  have t : g ≫ k.isoPullback.hom = h.isoPullback.hom ≫ m := by
    unfold g
    erw [Category.assoc,Category.assoc,k.isoPullback.inv_hom_id,Category.comp_id]
  have d : g ≫ j = i ≫ f.left := by
    rw [← k.isoPullback_hom_fst,← Category.assoc,t,Category.assoc,
      (Over.isPullback_pullback_map_left r f).w,← Category.assoc,h.isoPullback_hom_fst]
  have o : g.IsOver (Spec (.of K)) := by
    constructor
    conv_lhs =>
      rhs
      rw [← k.isoPullback_hom_snd]
    rw [← Category.assoc,t,Category.assoc]
    exact (congrArg (h.isoPullback.hom ≫ ·) (Over.w ((Over.pullback r).map f))).trans h.isoPullback_hom_snd
  have a₁ : IsIso g := degree_one_iso g (by
    rw [← v,LineBundleClass.pullback_comp,d,← LineBundleClass.pullback_comp,u,v])
  have e : m = h.isoPullback.inv ≫ g ≫ k.isoPullback.hom := by
    rw [t,h.isoPullback.inv_hom_id_assoc]
  change IsIso m
  rw [e]
  infer_instance
end

section
/-! A relative isomorphism for two families of polarized projective lines. -/
variable (p : X ⟶ S) (q : Y ⟶ S) (g : X ⟶ Y) (h : g ≫ q = p)

include h in
theorem polarized_iso [IsProper p] [Flat p] [IsSeparated q] [IsLocallyNoetherian Y]
    (L : LineBundleClass Y)
    (a : ∀ s : S, PolarLine p (LineBundleClass.pullback g L) (S.fromSpecResidueField s))
    (b : ∀ s : S, PolarLine q L (S.fromSpecResidueField s)) : IsIso g := by
  have : IsProper (g ≫ q) := h.symm ▸ ‹IsProper p›
  have : IsProper g := IsProper.of_comp g q
  let f : Over.mk p ⟶ Over.mk q := Over.homMk g h
  have : IsProper f.left := inferInstanceAs (IsProper g)
  have : LocallyOfFinitePresentation f.left := inferInstanceAs (LocallyOfFinitePresentation g)
  have : Flat (Over.mk p).hom := inferInstanceAs (Flat p)
  exact iso_by_fibres f (fun s => iso_on_lines f _ L (a s) (b s))
end

section
/-! Twisting by a line on the base preserves the fibrewise condition over any residue field. -/
variable {p : X ⟶ S} {L : LineBundleClass X} {r : Spec (.of K) ⟶ S}

theorem polar_standard {R : Type u} [CommRing R] (t : Spec (.of K) ⟶ Spec (.of R)) :
    PolarLine (projectiveLine R ↘ Spec (.of R)) (projectiveLine.twistingSheafClass R 1) t := by
  let : Algebra R K := (Spec.preimage t).hom.toAlgebra
  exact ⟨projectiveLine.baseChangeProjection R K,
    (projectiveLine.isPullback_baseChangeProjection_of_spec R t).flip,
    projectiveLine.pullback_twistingSheafClass_baseChangeProjection R K 1⟩

theorem PolarLine.untwist {M : LineBundleClass S} {N : LineBundleClass X}
    (a : PolarLine p L r) (e : L = LineBundleClass.pullback p M * N) :
    PolarLine p N r := by
  obtain ⟨i,h,u⟩ := a
  have b : LineBundleClass.pullback r M = 1 :=
    pullback_eq_one_of_constant r (r (IsLocalRing.closedPoint K))
      (fun _ => congrArg r (Subsingleton.elim _ _)) M
  rw [e,LineBundleClass.pullback_mul,LineBundleClass.pullback_comp,h.w,
    ← LineBundleClass.pullback_comp,b,LineBundleClass.pullback_one,one_mul] at u
  exact ⟨i,h,u⟩
end

section
/-! Polarized line fibres ascend and descend along Cartesian changes of the base. -/
variable {p : X ⟶ S} {q : Y ⟶ T} {a : Y ⟶ X} {b : T ⟶ S}
  {L : LineBundleClass X} {r : Spec (.of K) ⟶ T}

theorem PolarLine.descend (d : PolarLine q (LineBundleClass.pullback a L) r)
    (h : IsPullback a q p b) : PolarLine p L (r ≫ b) := by
  obtain ⟨i,k,v⟩ := d
  exact ⟨i ≫ a,k.paste_horiz h,(LineBundleClass.pullback_comp i a L).symm.trans v⟩

theorem PolarLine.ascend (d : PolarLine p L (r ≫ b)) (h : IsPullback a q p b) :
    PolarLine q (LineBundleClass.pullback a L) r := by
  obtain ⟨i,k,v⟩ := d
  let w := projectiveLine K ↘ Spec (.of K)
  have e : i ≫ p = (w ≫ r) ≫ b := k.w.trans (Category.assoc _ _ _).symm
  let j := h.lift i (w ≫ r) e
  have z : j ≫ a = i := h.lift_fst _ _ _
  have t : j ≫ q = w ≫ r := h.lift_snd _ _ _
  refine ⟨j,IsPullback.of_right ?_ t h,?_⟩
  · rw [z]; exact k
  · rw [LineBundleClass.pullback_comp,z,v]
end

section
/-! Test the product square over all residue fields. -/
variable (p : X ⟶ S) (z : X ⟶ T) (s : S ⟶ Y) (b : T ⟶ Y)
    [IsLocallyNoetherian S] [IsProper p] [Flat p] [IsSeparated b] [LocallyOfFiniteType b]

/-- A morphism which restricts to the complete degree one system on
every line fibre is a product chart over the whole base. -/
theorem ruling_cartesian (w : p ≫ s = z ≫ b) (L : LineBundleClass T)
    (a : ∀ x : S, PolarLine p (LineBundleClass.pullback z L) (S.fromSpecResidueField x))
    (c : ∀ x : S, PolarLine b L (S.fromSpecResidueField x ≫ s)) : IsPullback p z s b := by
  let q := pullback.fst s b
  let t := pullback.snd s b
  let g := pullback.lift p z w
  have i : g ≫ q = p := pullback.lift_fst _ _ _
  have j : g ≫ t = z := pullback.lift_snd _ _ _
  have : IsLocallyNoetherian (Limits.pullback s b) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst s b)
  have : IsIso g := polarized_iso p q g i (LineBundleClass.pullback t L)
    (by rw [LineBundleClass.pullback_comp,j]; exact a)
    (fun x => (c x).ascend (IsPullback.of_hasPullback s b).flip)
  refine (IsPullback.of_hasPullback s b).of_iso' (asIso g) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · exact i.trans (Category.comp_id _).symm
  · exact j.trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
end

end
end EPI.Incidence.Coble.NormalPencil
