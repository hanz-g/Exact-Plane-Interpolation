import RelativeFibre

/-! # The actual smooth proper fixed-frame family and Proposition 2.6

A translation on the relative affine chart carries any one of the
sections to a constant section. Smoothness follows on that chart
from flat base change of the blow-up over the coefficient field.
The disjointness of the sections then gives smoothness of the entire
family. The last theorem constructs this family and applies all three
conclusions of Proposition 2.6, without a full-slice premise.
-/

namespace EPI.Incidence.SurfaceTrace
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}}
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open MonoidalCategory CategoryTheory.Limits
open MonoidalClosed EPI.Incidence.NormalDirections.Tangent
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
open EPI.Incidence.NormalDirections.Nested
open TauCeti.AlgebraicGeometry.BlowupTower
open EPI.Incidence.NormalDirections EPI.Incidence.PlaneMotion
variable {Y : Scheme.{u}}
open EPI.ExtRow
open EPI.ExtRow.Thickening EPI.Incidence.Coble.NormalPencil
open IsLocalRing EPI.ActualNormalConnecting.Realized
open LineExtension
attribute [-instance] TrivSqZeroExt.algebra' TrivSqZeroExt.module
open Module
open scoped Matrix
open Scheme.IdealSheafData Opposite
open EPI.NativeProductBlowupTower
open RingTheory.Sequence

section
variable {k A R B : CommRingCat.{u}} (c : k ⟶ A) (j : k ⟶ R)
  (g : A ⟶ B) (p : R ⟶ B) (sq : IsPushout c j g p)
  (t : Fin 2 → A)
  (gen : ∀ (D : CommRingCat.{u}) (v w : A ⟶ D), c ≫ v = c ≫ w →
    (∀ i, v (t i) = w (t i)) → v = w)
  (free : ∀ (D : CommRingCat.{u}) (f : k ⟶ D) (v : Fin 2 → D),
    ∃ h : A ⟶ D, c ≫ h = f ∧ ∀ i, h (t i) = v i)

include sq gen free in
/-- A relative change of origin sends one affine section to any other. -/
theorem shift_between_sections (d l : B ⟶ R) (hd : p ≫ d = 𝟙 R) (hl : p ≫ l = 𝟙 R) :
    ∃ e : B ≅ B, p ≫ e.hom = p ∧ e.hom ≫ d = l := by
  have act (a : Fin 2 → R) :
      ∃ v : B ⟶ B, p ≫ v = p ∧ ∀ i, v (g (t i)) = g (t i) + p (a i) := by
    obtain ⟨h,hh,ht⟩ := free B (j ≫ p) (fun i => g (t i) + p (a i))
    refine ⟨sq.desc h p hh,sq.inr_desc _ _ _,fun i => ?_⟩
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (sq.inl_desc h p hh)) _).trans (ht i)
  have unique (f m : B ⟶ B) (hf : p ≫ f = p) (hm : p ≫ m = p)
      (h : ∀ i, m (f (g (t i))) = g (t i)) : f ≫ m = 𝟙 B := by
    have v : p ≫ f ≫ m = p := by rw [← Category.assoc,hf,hm]
    refine sq.hom_ext (gen _ _ _ ?_ (by exact h)) (by rw [v,Category.comp_id])
    rw [← Category.assoc,sq.w,Category.assoc,v,Category.comp_id,← sq.w]
  let a := fun i => l (g (t i)) - d (g (t i))
  obtain ⟨f,hf,tf⟩ := act a
  obtain ⟨m,hm,tm⟩ := act (-a)
  have fp (x : R) : f (p x) = p x := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hf) x
  have mp (x : R) : m (p x) = p x := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm) x
  have dp (x : R) : d (p x) = x := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hd) x
  have fm : f ≫ m = 𝟙 B := unique f m hf hm fun i => by
    rw [tf,map_add,mp,tm,Pi.neg_apply,map_neg,add_assoc,neg_add_cancel,add_zero]
  have mf : m ≫ f = 𝟙 B := unique m f hm hf fun i => by
    rw [tm,map_add,fp,tf,Pi.neg_apply,map_neg,add_assoc,add_neg_cancel,add_zero]
  refine ⟨⟨f,m,fm,mf⟩,hf,?_⟩
  change f ≫ d = l
  have h : p ≫ f ≫ d = p ≫ l := by rw [← Category.assoc,hf,hd,hl]
  refine sq.hom_ext (gen _ _ _ ?_ ?_) h
  · rw [← Category.assoc,sq.w,Category.assoc,h,← Category.assoc,← sq.w,Category.assoc]
  · intro i
    change d (f (g (t i))) = l (g (t i))
    rw [tf,map_add,dp]
    exact add_sub_cancel _ _
end

section
variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
  {U : X.Opens} (a : IsAffineOpen U)

/-- The structure morphism written in the coordinate ring of an affine open. -/
theorem chart_projection :
    a.fromSpec ≫ X ↘ Spec (.of R) =
      Spec.map ((X.baseRingToStructurePresheaf R).app (op U)) := by
  apply AlgebraicGeometry.ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of R)).inv,
    ← Scheme.ΓSpecIso_inv_naturality,Scheme.baseRingToStructurePresheaf_app_eq_appLE,
    Category.assoc,← a.fromSpec_appLE_self]
  erw [Scheme.Hom.appLE_comp_appLE a.fromSpec (X ↘ Spec (.of R)) ⊤ U ⊤
    le_top a.fromSpec_preimage_self.ge]
  erw [Scheme.Hom.appLE_eq_app (a.fromSpec ≫ X ↘ Spec (.of R)) (U:=⊤)]
  exact a.fromSpec_preimage_self.ge

variable (z w : Spec (.of R) ⟶ X)
   [IsClosedImmersion z] [IsClosedImmersion w]
   (hz : ⊤ ≤ z ⁻¹ᵁ U) (hw : ⊤ ≤ w ⁻¹ᵁ U)
   (e : Γ(X,U) ≅ Γ(X,U))
   (pe : (X.baseRingToStructurePresheaf R).app (op U) ≫ e.hom =
          (X.baseRingToStructurePresheaf R).app (op U))
   (de : e.hom ≫ evaluateOn z U hz = evaluateOn w U hw)

include pe de in
theorem affine_shift :
    ∃ (v : Spec Γ(X,U) ⟶ X), IsOpenImmersion v ∧
      v ≫ X ↘ Spec (.of R) = a.fromSpec ≫ X ↘ Spec (.of R) ∧
      z.ker.comap a.fromSpec = w.ker.comap v := by
  let v := Spec.map e.hom ≫ a.fromSpec
  let u := Spec.map (evaluateOn z U hz)
  have hu : u ≫ a.fromSpec = z := evaluateOn_recover z U hz a
  have hv : u ≫ v = w := by
    rw [show u ≫ v = Spec.map (e.hom ≫ evaluateOn z U hz) ≫ a.fromSpec by
      rw [Spec.map_comp,Category.assoc],de]
    exact evaluateOn_recover w U hw a
  have : IsOpenImmersion v := by unfold v; infer_instance
  refine ⟨v,this,?_,?_⟩
  · unfold v
    rw [Category.assoc,chart_projection,← Spec.map_comp,pe]
  · have t : IsPullback u (𝟙 _) a.fromSpec z :=
      IsPullback.of_vert_isIso_mono ⟨hu.trans (Category.id_comp _).symm⟩
    have t' : IsPullback u (𝟙 _) v w :=
      IsPullback.of_vert_isIso_mono ⟨hv.trans (Category.id_comp _).symm⟩
    rw [← ker_eq_comap_of_isPullback z t,← ker_eq_comap_of_isPullback w t']
end

section
variable {R K : Type u} [CommRing R] [Field K] [Algebra K R]
   {V : Type u} [AddCommGroup V] [Module K V]
   (B : Basis (Fin 3) K V) [X.Over (Spec (.of R))]
   (G : X ⟶ Proj (homogeneousSubmodule K V))
   (b : IsPullback G (X ↘ Spec (.of R))
     (Proj (homogeneousSubmodule K V) ↘ Spec (.of K))
     (Spec.map (CommRingCat.ofHom (algebraMap K R))))
   (z : Spec (.of R) ⟶ X) [IsClosedImmersion z]
   (hz : z ≫ X ↘ Spec (.of R) = 𝟙 _)
   (inU : ⊤ ≤ z ⁻¹ᵁ (G ⁻¹ᵁ chart B 0))

include b hz inU in
theorem straighten_section :
    let U := G ⁻¹ᵁ chart B 0
    ∃ (c : Spec (.of K) ⟶ Proj (homogeneousSubmodule K V)),
      IsClosedImmersion c ∧ c ≫ Proj (homogeneousSubmodule K V) ↘ Spec (.of K) = 𝟙 _ ∧
      ∃ (a : IsAffineOpen U) (v : Spec Γ(X,U) ⟶ X), IsOpenImmersion v ∧
      v ≫ X ↘ Spec (.of R) = a.fromSpec ≫ X ↘ Spec (.of R) ∧
      z.ker.comap a.fromSpec = c.ker.comap (v ≫ G) := by
  let U := chart B 0
  let W := G ⁻¹ᵁ U
  let P := Proj (homogeneousSubmodule K V)
  let π := P ↘ Spec (.of K)
  let p := X ↘ Spec (.of R)
  let t := Spec.map (CommRingCat.ofHom (algebraMap K R))
  have a := isAffineOpen_chart B 0
  have : IsAffineHom G := MorphismProperty.of_isPullback b.flip inferInstance
  have w : IsAffineOpen W := a.preimage G
  obtain ⟨r,hr,_⟩ := motion_evaluation B 0 (0 : Fin 2 → K)
  obtain ⟨c,hc,dc⟩ := chart_point a r
  have q : c ≫ π = 𝟙 _ := by
    have e := chart_point_base (K:=K) c hc (by rw [dc]; exact hr)
    exact e.trans (Spec.map_id _)
  have := Module.Finite.of_basis B
  have : IsClosedImmersion c := c.isClosedImmersion_of_comp_eq_id q
  have eq : (t ≫ c) ≫ π = 𝟙 _ ≫ t := by
    rw [Category.assoc,q,Category.id_comp,Category.comp_id]
  let y := b.lift (t ≫ c) (𝟙 _) eq
  have gy : y ≫ G = t ≫ c := b.lift_fst _ _ _
  have py : y ≫ p = 𝟙 _ := b.lift_snd _ _ _
  have sy : IsPullback y t G c := by
    refine IsPullback.of_right ?_ gy b.flip
    rw [py,q]
    exact IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩
  have : IsClosedImmersion y := MorphismProperty.of_isPullback sy.flip inferInstance
  have hy : ⊤ ≤ y ⁻¹ᵁ W := by
    change ⊤ ≤ (y ≫ G) ⁻¹ᵁ U
    rw [gy]
    intro x _
    exact hc (show t x ∈ ⊤ from trivial)
  let f := (X.baseRingToStructurePresheaf R).app (op W)
  have sq : IsPushout (plane_ring B) (CommRingCat.ofHom (algebraMap K R)) (G.app U) f := by
    have l := isPushout_baseRingToStructurePresheaf_app_of_flat b
      a.isCompact a.isQuasiSeparated (W':=W) rfl
    rw [Scheme.Hom.app_eq_appLE G (U:=U)]
    exact l
  have free (D : CommRingCat.{u}) (l : CommRingCat.of K ⟶ D) (v : Fin 2 → D) :
      ∃ h : Γ(P, U) ⟶ D, plane_ring B ≫ h = l ∧ ∀ i, h (offset B 0 i) = v i := by
    let _ := l.hom.toAlgebra
    exact motion_evaluation B 0 v
  obtain ⟨e,he,ee⟩ := shift_between_sections _ _ _ _ sq (offset B 0) (plane_ring_ext B 0)
    free _ _ (evaluateOn_base z W inU hz) (evaluateOn_base y W hy py)
  obtain ⟨v,hv,pv,dv⟩ := affine_shift w z y inU hy e he ee
  exact ⟨c,inferInstance,q,w,v,hv,pv,by
    rw [dv,ker_eq_comap_of_isPullback c sy,comap_comp]⟩
end

section
variable {S : Scheme.{u}} (p : X ⟶ S)
  {I : X.IdealSheafData}

theorem smooth_near_centre (x : I.blowup)
    {Y : Scheme.{u}} (v : Y ⟶ X) [IsOpenImmersion v]
    (hx : I.blowupToBase x ∈ Set.range v)
    {Z : Scheme.{u}} (a : Z ⟶ I.blowup) (d : Z ⟶ Y)
    (b : IsPullback a d I.blowupToBase v) (sm : Smooth (d ≫ v ≫ p)) :
    ∃ U : I.blowup.Opens, x ∈ U ∧ Smooth (U.ι ≫ I.blowupToBase ≫ p) := by
  have : IsOpenImmersion a := MorphismProperty.of_isPullback b.flip inferInstance
  refine ⟨a.opensRange,?_,?_⟩
  · have w : x ∈ Set.range (pullback.fst I.blowupToBase v) := by
      rw [Scheme.Pullback.range_fst]
      exact hx
    obtain ⟨y,hy⟩ := w
    exact ⟨b.isoPullback.inv y,by rw [← Scheme.Hom.comp_apply,b.isoPullback_inv_fst,hy]⟩
  · rw [← a.isoOpensRange_inv_comp,Category.assoc,← Category.assoc a,b.w,Category.assoc]
    infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- To prove smoothness of a relative blow-up, it is enough to work
in open charts around the centre, provided the ambient family is smooth. -/
theorem smooth_of_open_blowups [Smooth p]
    (localCharts : ∀ x ∈ I.support, ∃ (Y : Scheme.{u}) (v : Y ⟶ X),
      IsOpenImmersion v ∧ x ∈ Set.range v ∧ Smooth ((I.comap v).blowupToBase ≫ v ≫ p)) :
    Smooth (I.blowupToBase ≫ p) := by
  have near (x : I.blowup) :
      ∃ U : I.blowup.Opens, x ∈ U ∧ Smooth (U.ι ≫ I.blowupToBase ≫ p) := by
    by_cases h : I.blowupToBase x ∈ I.support
    · obtain ⟨Y,v,hi,hv,hsm⟩ := localCharts _ h
      exact smooth_near_centre p x v hv _ _ (I.isPullback_blowupMap_of_flat v).flip hsm
    · let V : X.Opens := I.support.compl
      have hv : I.blowupToBase x ∈ Set.range V.ι := by rw [Scheme.Opens.range_ι]; exact h
      obtain ⟨a,b⟩ := away_square I V.ι (fun y => y.2)
      exact smooth_near_centre p x V.ι hv a _ b (by rw [Category.id_comp]; infer_instance)
  choose U hx hsm using near
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P:=@AlgebraicGeometry.Smooth.{u})
    (f:=I.blowupToBase ≫ p) U ?_ hsm
  exact top_le_iff.mp fun x _ => (le_iSup U x : U x ≤ iSup U) (hx x)
end

section
variable {S : Scheme.{u}} (p : X ⟶ S) [Smooth p]
   {n : ℕ} (D : Fin n → X.IdealSheafData)
   (dis : ∀ i j x, x ∈ (D i).support → x ∈ (D j).support → i = j)
   (sm : ∀ i, Smooth ((D i).blowupToBase ≫ p))

include sm dis in
/-- Pairwise disjoint centres can be treated one at a time. -/
theorem smooth_product_blowup : Smooth ((∏ i, D i).blowupToBase ≫ p) := by
  apply smooth_of_open_blowups
  intro x hx
  obtain ⟨i,hi⟩ : ∃ i, x ∈ (D i).support := by
    by_contra! h
    exact avoid_product D Finset.univ x (fun i _ => h i) hx
  let J := ∏ j ∈ Finset.univ.erase i, D j
  let U : X.Opens := J.support.compl
  have h : x ∈ U := by
    apply avoid_product
    intro j hj hn
    exact (Finset.mem_erase.mp hj).1 (dis i j x hi hn).symm
  refine ⟨_,U.ι,inferInstance,⟨⟨x,h⟩,rfl⟩,?_⟩
  have one : J.comap U.ι = ⊤ :=
    (comap_eq_top_iff J U.ι).mpr (top_le_iff.mp fun y _ => y.2)
  have eq : (∏ j, D j).comap U.ι = (D i).comap U.ι := by
    rw [← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i),comap_mul,one]
    exact mul_one _
  rw [eq]
  have b := (D i).isPullback_blowupMap_of_flat U.ι
  have : IsOpenImmersion ((D i).blowupMap U.ι) := MorphismProperty.of_isPullback b inferInstance
  have := sm i
  rw [← Category.assoc,b.w,Category.assoc]
  infer_instance
end

section
variable {R K : Type u} [CommRing R] [Field K] [Algebra K R]
   {V : Type u} [AddCommGroup V] [Module K V]
   (B : Basis (Fin 3) K V) [X.Over (Spec (.of R))]
   (G : X ⟶ Proj (homogeneousSubmodule K V))
   (b : IsPullback G (X ↘ Spec (.of R))
     (Proj (homogeneousSubmodule K V) ↘ Spec (.of K))
     (Spec.map (CommRingCat.ofHom (algebraMap K R))))
   (z : Spec (.of R) ⟶ X) [IsClosedImmersion z]
   (hz : z ≫ X ↘ Spec (.of R) = 𝟙 _)
   (inU : ⊤ ≤ z ⁻¹ᵁ (G ⁻¹ᵁ chart B 0))

include b hz inU in
/-- The blow-up of a section in the affine plane chart is smooth
over the entire base. No smoothness of that base over the field is used. -/
theorem smooth_graph_blowup [IsAlgClosed K] :
    Smooth (z.ker.blowupToBase ≫ X ↘ Spec (.of R)) := by
  let P := Proj (homogeneousSubmodule K V)
  let π := P ↘ Spec (.of K)
  let p := X ↘ Spec (.of R)
  have := Module.Finite.of_basis B
  have sm : SmoothOfRelativeDimension 2 π := by
    change SmoothOfRelativeDimension 2 (projToSpec K V)
    simpa using smoothOfRelativeDimension_projToSpec K B
  have : Smooth π := SmoothOfRelativeDimension.smooth 2 π
  have : Smooth p := MorphismProperty.of_isPullback b inferInstance
  have : Flat G := MorphismProperty.of_isPullback b.flip inferInstance
  obtain ⟨c,hc,pc,a,v,hv,pv,dv⟩ := straighten_section B G b z hz inU
  have csm : Smooth (c.ker.blowupToBase ≫ π) := by
    let o : Spec (.of K) := Classical.arbitrary _
    have m : Set.range c = {c o} := by
      ext y
      constructor
      · rintro ⟨u,rfl⟩
        rw [Subsingleton.elim u o]
        exact Set.mem_singleton _
      · rintro rfl
        exact ⟨o,rfl⟩
    have cl : IsClosed ({c o} : Set P) := m ▸ c.isClosedEmbedding.isClosed_range
    rw [c.ker_eq_vanishingIdeal_closure_range,m]
    exact @SmoothOfRelativeDimension.smooth 2 _ _ _ (next_smooth K cl)
  have t := (c.ker.isPullback_blowupMap_of_flat G).flip.paste_vert b
  have sm' : Smooth ((c.ker.comap G).blowupToBase ≫ p) :=
    MorphismProperty.of_isPullback t csm
  apply smooth_of_open_blowups
  intro x hx
  refine ⟨_,a.fromSpec,inferInstance,?_,?_⟩
  · rw [a.range_fromSpec]
    have w : x ∈ Set.range z := by
      rw [← z.isClosedEmbedding.isClosed_range.closure_eq,← Scheme.Hom.support_ker]
      exact hx
    obtain ⟨y,rfl⟩ := w
    exact inU (show y ∈ ⊤ from trivial)
  · rw [← pv,dv,comap_comp]
    have s := (c.ker.comap G).isPullback_blowupMap_of_flat v
    have : IsOpenImmersion ((c.ker.comap G).blowupMap v) :=
      MorphismProperty.of_isPullback s hv
    rw [← Category.assoc,s.w,Category.assoc]
    infer_instance
end

section
variable {R K : Type u} [CommRing R] [Field K] [Algebra K R]
   {V : Type u} [AddCommGroup V] [Module K V]
   (hV : Module.finrank K V = 3) [X.Over (Spec (.of R))]
   (G : X ⟶ Proj (homogeneousSubmodule K V))
   (b : IsPullback G (X ↘ Spec (.of R))
     (Proj (homogeneousSubmodule K V) ↘ Spec (.of K))
     (Spec.map (CommRingCat.ofHom (algebraMap K R))))
   [IsLocalRing R] [IsAlgClosed K] [IsNoetherianRing R] {n : ℕ}
   (z : Fin n → (Spec (.of R) ⟶ X)) [∀ i, IsClosedImmersion (z i)]
   (hz : ∀ i, z i ≫ X ↘ Spec (.of R) = 𝟙 _)
   (o : Spec (.of (ResidueField R)))
   (dist : Function.Injective (fun i => z i (Nested.closedPoint R o)))
   {J : X.IdealSheafData} (e : J = ∏ i, (z i).ker)

include hV b hz dist e in
/-- The family of blow-ups at a configuration of disjoint sections
is smooth and proper. Each section may use a different affine chart. -/
theorem graph_smooth_proper :
    Smooth (J.blowupToBase ≫ X ↘ Spec (.of R)) ∧
    IsProper (J.blowupToBase ≫ X ↘ Spec (.of R)) := by
  have := Module.finite_of_finrank_eq_succ hV
  let P := Proj (homogeneousSubmodule K V)
  let p := X ↘ Spec (.of R)
  have : IsProper p := MorphismProperty.of_isPullback b inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have sm : SmoothOfRelativeDimension 2 (P ↘ Spec (.of K)) := by
    change SmoothOfRelativeDimension 2 (projToSpec K V)
    simpa using smoothOfRelativeDimension_projToSpec K (Module.finBasisOfFinrankEq K V hV)
  have := SmoothOfRelativeDimension.smooth 2 (P ↘ Spec (.of K))
  have : Smooth p := MorphismProperty.of_isPullback b inferInstance
  refine ⟨?_,inferInstance⟩
  rw [e]
  refine smooth_product_blowup p (fun i => (z i).ker) (section_disjoint z hz o dist) ?_
  intro i
  obtain ⟨B,hB⟩ := section_in_chart (Module.finBasisOfFinrankEq K V hV) (z i ≫ G)
  exact smooth_graph_blowup B G b (z i) (hz i) hB
end

universe v w w'
section
attribute [local instance 3000] groupModule
variable {R : Type u} [CommRing R] [IsRegularLocalRing R] [IsAlgClosed (ResidueField R)]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))
  (p : Y ⟶ Spec (.of R)) [Smooth p] [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R))
  {V : Type u} [AddCommGroup V] [Module (ResidueField R) V] {n : ℕ}
  (hV : Module.finrank (ResidueField R) V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule (ResidueField R) V)) n X)
  (hT : IsRegularPointTower _ T)
  [T.toBase.IsOver (Spec (.of (ResidueField R)))]
/-- The KS and obstruction conclusions, and the three assertions of
Proposition 2.6. On the constructed family no extra full-slice input
is required, even for the logarithmic criterion. -/
def SliceConclusions : Prop :=
    let H := marked_plane (ResidueField R) hV T hT
    letI := H.2.1
    letI := H.2.2.1
    letI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of (ResidueField R)))
    Subsingleton (Cohomology (tangent (ResidueField R) X) 2) ∧
    Function.Surjective (kodairaSpencer (ResidueField R) (closedPoint R) p b) ∧
    ∀ {J : Type v} [Fintype J] (I : J → X.IdealSheafData)
      [∀ a, IsIntegral (I a).subscheme]
      [∀ a, SmoothOfRelativeDimension 1 ((I a).subscheme ↘ Spec (.of (ResidueField R)))]
      (d : ∀ a, (I a).IsEffectiveCartier),
    (∀ a, classIntersectionNumber (ResidueField R) X (Coble.SectionCurve.divisor (d a)) (Coble.SectionCurve.divisor (d a)) < 0) →
    (Realizes (ResidueField R) (closedPoint R) p b I ↔
      Function.Surjective (normalArrow (ResidueField R) I ∘
        kodairaSpencer (ResidueField R) (closedPoint R) p b)) ∧
    (Realizes (ResidueField R) (closedPoint R) p b I →
    ∃ N : J → InvertibleSheaf Y, (∀ a, Nonempty ((divLine (d a)).obj ≅
      (Scheme.Modules.pullback r).obj (N a).obj)) ∧ ∃ A : ∀ a, SectionModel p (N a),
      SectionBlocks.{u,v,u,u,w,w'} (fun a => (A a).test) (fun a => normalLength (ResidueField R) (I a)) ∧
      ∀ a, (normalLength (ResidueField R) (I a) : ℤ) =
      (Module.finrank (ResidueField R)
        (Cohomology (InvertibleSheaf.trivial (I a).subscheme).obj 1) : ℤ) -
          1 - classIntersectionNumber (ResidueField R) X (Coble.SectionCurve.divisor (d a)) (Coble.SectionCurve.divisor (d a))) ∧
    ((∀ x, CrossingsAt (ResidueField R) I x) →
      (Function.Surjective (normalArrow (ResidueField R) I ∘
        kodairaSpencer (ResidueField R) (closedPoint R) p b) ↔
        Subsingleton (Cohomology
          (functional (logTangent (ResidueField R) I) ⊗
            differentialForms (ResidueField R) (X ↘ Spec (.of (ResidueField R))) 2) 0)))

include s hs base in
theorem slice_conclusions [IsProper p] (marks : TowerMarks (ResidueField R) r T)
    (H : FullMarkedSlice T p r) : SliceConclusions p b hV T hT := by
  obtain ⟨obstruction,onto⟩ := FullMarkedSlice.ks_onto s hs base p b hV T hT H
  refine ⟨obstruction,onto,?_⟩
  intro J f I integral smooth d neg
  obtain ⟨joint,blocks,log⟩ :=
    simultaneous_normal_directions s hs base p b I d hV T hT marks neg
  exact ⟨joint,blocks,log H⟩
end

section
theorem coefficient_closed {R : Type u} [CommRing R] [IsLocalRing R]
    [Algebra (ResidueField R) R] (hs : Function.RightInverse (algebraMap (ResidueField R) R) (residue R)) :
    closedPoint R ≫ Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R)) = 𝟙 _ := by
  have e : CommRingCat.ofHom (algebraMap (ResidueField R) R) ≫ CommRingCat.ofHom (residue R) = 𝟙 _ := by
    ext x
    exact hs x
  rw [Nested.closedPoint,← Spec.map_comp,e,Spec.map_id]

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [Algebra (ResidueField R) R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  [IsAlgClosed (ResidueField R)]
  {V : Type u} [AddCommGroup V] [Module (ResidueField R) V] {n : ℕ}
  {Z : Scheme.{u}} [Z.Over (Spec (.of R))]
  (G : Z ⟶ Proj (homogeneousSubmodule (ResidueField R) V))
  (pb : IsPullback G (Z ↘ Spec (.of R))
    (Proj (homogeneousSubmodule (ResidueField R) V) ↘ Spec (.of (ResidueField R)))
    (Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R))))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) =
    Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R)))
  (hs : Function.RightInverse (algebraMap (ResidueField R) R) (residue R))
  (o : Spec (.of (ResidueField R)))
  (B : Module.Basis (Fin 3) (ResidueField R) V)
  (q : Fin n → Fin 3 → ResidueField R)
  (norm : ∀ i, q i 0 = 1)
  (frame : Frame.Marking (ResidueField R) q)
  (u : Fin n → Fin 2 → maximalIdeal R)
  (inj : Function.Injective q)

set_option maxHeartbeats 600000 in
include base norm inj in
/-- Proposition 2.6 on the full fixed-frame family constructed from
normalized, distinct points and first-order independent displacements.
All projective and blow-up charts, marked classes, smoothness and
properness are proved here. -/
theorem full_frame_proposition (par : SliceParameters frame.indices u) :
    ∃ z : Fin n → (Spec (.of R) ⟶ Z),
      (∀ i, IsClosedImmersion (z i)) ∧
      (∀ i, z i ≫ Z ↘ Spec (.of R) = 𝟙 _) ∧
      Function.Injective (fun i => z i (closedPoint R o)) ∧
      (∀ i, ∃ h : ⊤ ≤ (z i) ⁻¹ᵁ (G ⁻¹ᵁ chart B 0),
        ∀ k, evaluateOn (z i) _ h (G.app (chart B 0) (offset B (q i) k)) = (u i k : R)) ∧
      let J := ∏ i, (z i).ker
      let p := J.blowupToBase ≫ Z ↘ Spec (.of R)
      IsProper p ∧ ∃ (_ : Smooth p) (hV : Module.finrank (ResidueField R) V = 3)
        (X : Scheme.{u}) (T : BlowupTower (Proj (homogeneousSubmodule (ResidueField R) V)) n X)
        (_ : X.Over (Spec (.of (ResidueField R)))) (_ : T.toBase.IsOver (Spec (.of (ResidueField R)))),
        InOrder (fun i => (z i).ker.comap (centralMap pb (closedPoint R) (coefficient_closed hs))) T ∧
        ∃ r : X ⟶ J.blowup,
        IsPullback r T.toBase J.blowupToBase (centralMap pb (closedPoint R) (coefficient_closed hs)) ∧
        ∃ (hT : IsRegularPointTower _ T)
          (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R)),
          TowerMarks (ResidueField R) r T ∧ Nonempty (FullMarkedSlice T p r) ∧
          SliceConclusions p b hV T hT := by
  obtain ⟨z,ci,hz,dist,values,X,T,ov,toBase,ord,r,sq,hT,b,marks,⟨H⟩⟩ :=
    construct_fixed_slice G pb base (coefficient_closed hs) o B q norm frame u inj par
  let J := ∏ i, (z i).ker
  let p := J.blowupToBase ≫ Z ↘ Spec (.of R)
  have hV : Module.finrank (ResidueField R) V = 3 := by
    simpa using Module.finrank_eq_card_basis B
  obtain ⟨sm,proper⟩ := graph_smooth_proper hV G pb z hz o dist (J:=J) rfl
  exact ⟨z,ci,hz,dist,values,proper,sm,hV,X,T,ov,toBase,ord,r,sq,hT,b,marks,⟨H⟩,
    slice_conclusions (algebraMap _ _) hs base p b hV T hT marks H⟩
end

end
end EPI.Incidence.SurfaceTrace
