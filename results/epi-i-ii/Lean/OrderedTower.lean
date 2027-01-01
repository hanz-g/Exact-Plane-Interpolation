import GraphSections
import EPINativeProductBlowupTower
import TauCeti.AlgebraicGeometry.Blowup.CenterFiber
import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic

/-! # Ordered ordinary centres (I, Proposition 2.6)

An ordered tower is built by repeatedly pulling back the remaining point
ideals. It is isomorphic over the plane to the blow-up of their product.
For distinct closed points it is a regular point tower and the individual
exceptional schemes are smooth integral curves with the expected classes.
The last theorem still takes the comparison square for the special fibre.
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

section
variable {n : ℕ}

/-- Ordered ordinary centres. The newest blow-up has index zero, as in
the recursive definition of totalClass. -/
def InOrder : {n : ℕ} → {Y : Scheme.{u}} → (Fin n → X.IdealSheafData) →
    BlowupTower X n Y → Prop
  | _, _, _, .nil => True
  | _, _, D, .snoc T I => I = (D 0).comap T.toBase ∧ InOrder (fun i => D i.succ) T

theorem exists_ordered (D : Fin n → X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (T : BlowupTower X n Y), InOrder D T := by
  induction n with
  | zero => exact ⟨X,.nil,True.intro⟩
  | succ n ih =>
    obtain ⟨Y,T,H⟩ := ih (fun i => D i.succ)
    exact ⟨_, T.snoc ((D 0).comap T.toBase),rfl,H⟩

theorem ordered_product {D : Fin n → X.IdealSheafData} {T : BlowupTower X n Y}
    (order : InOrder D T) :
    ∃ e : Y ≅ (∏ i, D i).blowup, e.hom ≫ (∏ i, D i).blowupToBase = T.toBase := by
  induction T with
  | nil =>
    have h : (∏ i, D i).IsEffectiveCartier := by
      rw [Finset.prod_of_isEmpty]
      exact isEffectiveCartier_top X
    have := h.isIso_blowupToBase
    exact ⟨(asIso _).symm,IsIso.inv_hom_id _⟩
  | @snoc n Y T I ih =>
    obtain ⟨hI,H⟩ := order
    let P := ∏ i : Fin n, D i.succ
    obtain ⟨e,he⟩ := ih H
    let L := (D 0).comap P.blowupToBase
    have h : I = L.comap e.hom := by
      rw [hI,← he,comap_comp]
    obtain ⟨a,ha,-⟩ := actual_native_product_blowup_tower P (D 0)
    rw [Fin.prod_univ_succ,mul_comm]
    refine ⟨blowupIso e h ≪≫ a,?_⟩
    rw [Iso.trans_hom,Category.assoc,ha,← Category.assoc,blowupIso_hom_blowupToBase,
      Category.assoc,he,toBase_snoc]
end

section
variable {n : ℕ} (L : LineBundleClass X)

theorem class_origin (T : BlowupTower X n Y) :
    totalClass L T 0 0 = 1 := by
  induction T with
  | nil => simp [totalClass]
  | @snoc n Y T I ih =>
    rw [totalClass_step]
    change LineBundleClass.pullback _ (totalClass L T 0 0) * _ = _
    rw [ih]
    simp

/-- Even before disjointness, each pulled-back point ideal is Cartier
and has the expected total exceptional class. -/
theorem ordered_exceptional {D : Fin n → X.IdealSheafData} {T : BlowupTower X n Y}
    (order : InOrder D T) (i : Fin n) :
    ∃ c : ((D i).comap T.toBase).IsEffectiveCartier,
      Coble.SectionCurve.divisor c = totalClass L T 0 (-Pi.single i 1) := by
  induction T with
  | nil => exact Fin.elim0 i
  | @snoc n Y T I ih =>
    obtain ⟨hI,H⟩ := order
    rw [toBase_snoc,comap_comp,totalClass_step]
    cases i using Fin.cases with
    | zero =>
      subst I
      refine ⟨isEffectiveCartier_comap_blowupToBase _,?_⟩
      have v : (fun i : Fin n => (-Pi.single 0 (1 : ℤ) : Fin (n+1) → ℤ) i.succ) = 0 := by
        funext j
        simp
      rw [v,class_origin]
      simp
      rfl
    | succ j =>
      obtain ⟨c,hc⟩ := ih H j
      refine ⟨c.comap_blowupToBase I,?_⟩
      have v : (fun i : Fin n => (-Pi.single j.succ 1 : Fin (n+1) → ℤ) i.succ) = -Pi.single j 1 := by
        funext i
        simp [Pi.single_apply,Fin.succ_inj]
      rw [v,← hc,Coble.SectionCurve.divisor, Coble.SectionCurve.divisor,
        LineBundleClass.pullback_inv,c.pullback_mk_toInvertibleSheaf (c.comap_blowupToBase I)]
      simp
end

section
variable {Z : Scheme.{u}}

theorem avoid_product {ι : Type*} (D : ι → Z.IdealSheafData)
    (t : Finset ι) (x : Z) (h : ∀ i ∈ t, x ∉ (D i).support) :
    x ∉ (∏ i ∈ t, D i).support := by
  induction t using Finset.induction_on with
  | empty => simp; exact fun e => e
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,support_mul]
    intro w
    exact Or.elim w (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem away_square (J : Z.IdealSheafData) (f : X ⟶ Z)
    (a : ∀ x, f x ∉ J.support) :
    ∃ r : X ⟶ J.blowup, IsPullback r (𝟙 X) J.blowupToBase f := by
  let U : Z.Opens := J.support.compl
  let V := J.blowupToBase ⁻¹ᵁ U
  have e : Set.range f ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact a x
  let l := IsOpenImmersion.lift U.ι f e
  have hl : l ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  let t := J.blowupToBase ∣_ U
  have : IsIso t := J.isIso_blowupToBase_restrict_compl_support
  have b : IsPullback (𝟙 X) (l ≫ inv t) l t :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have c : IsPullback t V.ι U.ι J.blowupToBase := isPullback_morphismRestrict _ _
  have d := (b.paste_vert c).flip
  rw [hl] at d
  exact ⟨_,d⟩

theorem away_point (J : Z.IdealSheafData) (p : Z) (hp : IsClosed ({p} : Set Z))
    (a : p ∉ J.support) (π : Y ⟶ Z) (e : Y ≅ J.blowup)
    (he : e.hom ≫ J.blowupToBase = π) :
    ∃ y : Y, IsClosed ({y} : Set Y) ∧
      (vanishingIdeal ⟨closure {p},isClosed_closure⟩).comap π =
        vanishingIdeal ⟨closure {y},isClosed_closure⟩ := by
  obtain ⟨r,b⟩ := away_square J (Z.fromSpecResidueField p)
    (fun x => by rw [Scheme.fromSpecResidueField_apply]; exact a)
  let l := r ≫ e.inv
  have c : IsPullback l (𝟙 _) π (Z.fromSpecResidueField p) :=
    b.of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _)
      (by simp [l]) (by simp) (by simp [← he]) (by simp)
  have : IsClosedImmersion (Z.fromSpecResidueField p) :=
    isClosed_singleton_iff_isClosedImmersion.mp hp
  have : IsClosedImmersion l := MorphismProperty.of_isPullback c.flip inferInstance
  let y := l (⊥ : PrimeSpectrum (Z.residueField p))
  have h : Set.range l = {y} := by
    ext x
    constructor
    · rintro ⟨w,rfl⟩
      exact Set.mem_singleton_iff.mpr (congrArg l (Subsingleton.elim _ _))
    · rintro rfl
      exact ⟨_,rfl⟩
  refine ⟨y,h ▸ l.isClosedEmbedding.isClosed_range,?_⟩
  rw [← Scheme.ker_fromSpecResidueField_eq_vanishingIdeal,
    ← ker_eq_comap_of_isPullback _ c,l.ker_eq_vanishingIdeal_closure_range,h]
  rfl
end

section
variable {n : ℕ} (K : Type u) [Field K] [IsAlgClosed K]
  [X.Over (Spec (.of K))] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]

theorem ordered_points {D : Fin n → X.IdealSheafData} {T : BlowupTower X n Y}
    (ord : InOrder D T) (c : Fin n → X) (inj : Function.Injective c)
    (closed : ∀ i, IsClosed ({c i} : Set X))
    (reduced : ∀ i, D i = vanishingIdeal ⟨closure {c i},isClosed_closure⟩) :
    IsRegularPointTower X T ∧
    SmoothOfRelativeDimension 2 (T.toBase ≫ X ↘ Spec (.of K)) := by
  induction T with
  | nil =>
    rw [toBase_nil,Category.id_comp]
    exact ⟨.nil,inferInstance⟩
  | @snoc n Y T I ih =>
    obtain ⟨hI,ord⟩ := ord
    have i' : Function.Injective (fun j : Fin n => c j.succ) :=
      fun _ _ e => Fin.succ_injective _ (inj e)
    obtain ⟨reg,sm⟩ := ih ord _ i' (fun j => closed j.succ) (fun j => reduced j.succ)
    let P := ∏ j : Fin n, D j.succ
    have h : c 0 ∉ P.support := by
      apply avoid_product (fun j : Fin n => D j.succ) Finset.univ
      intro j _ hj
      exact j.succ_ne_zero (inj ((point_support D c closed reduced j.succ _).mp hj).symm)
    obtain ⟨e,he⟩ := ordered_product ord
    obtain ⟨p,hp,ep⟩ := away_point P (c 0) (closed 0) h T.toBase e he
    rw [reduced,ep] at hI
    subst I
    let _ : Y.Over (Spec (.of K)) := ⟨T.toBase ≫ X ↘ Spec (.of K)⟩
    have : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of K)) := sm
    have := SmoothOfRelativeDimension.smooth 2 (Y ↘ Spec (.of K))
    have d := ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq (Y ↘ Spec (.of K)) 2).mp
      inferInstance).2 p hp
    refine ⟨reg.snoc p hp (isRegularLocalRing_stalk_of_smooth (Y ↘ Spec (.of K)) p) d,?_⟩
    rw [toBase_snoc,Category.assoc]
    exact next_smooth K hp
end

section

theorem subscheme_of_map (r : Y ⟶ X) [IsClosedImmersion r]
    (I : X.IdealSheafData) (h : r.ker = I) :
    ∃ e : I.subscheme ≅ Y, e.hom ≫ r = I.subschemeι := by
  have eq : r.ker = I.subschemeι.ker := by rw [h,ker_subschemeι]
  let l := IsClosedImmersion.lift r I.subschemeι eq.le
  have hl : l ≫ r = I.subschemeι := IsClosedImmersion.lift_fac _ _ _
  have : IsIso l := IsClosedImmersion.isIso_of_ker_eq I.subschemeι r l hl eq.symm
  exact ⟨asIso l,hl⟩

/-- Blowing up an additional disjoint centre preserves the whole
exceptional subscheme of the first, over the original base. -/
theorem untouched_exceptional (I J : X.IdealSheafData)
    (dis : ∀ x ∈ I.support, x ∉ J.support)
    (π : Y ⟶ X) (e : Y ≅ (I * J).blowup) (he : e.hom ≫ (I * J).blowupToBase = π) :
    let D := I.comap I.blowupToBase
    let E := I.comap π
    ∃ t : E.subscheme ≅ D.subscheme,
      t.hom ≫ D.subschemeι ≫ I.blowupToBase = E.subschemeι ≫ π := by
  intro D E
  let L := J.comap I.blowupToBase
  obtain ⟨w,hw,-⟩ := actual_native_product_blowup_tower I J
  have ha (x : D.subscheme) : D.subschemeι x ∉ L.support := by
    have h : D.subschemeι x ∈ Set.range D.subschemeι := ⟨x,rfl⟩
    rw [range_subschemeι] at h
    unfold D at h
    rw [support_comap] at h
    unfold L
    rw [support_comap]
    exact dis _ h
  obtain ⟨r,b⟩ := away_square L D.subschemeι ha
  let g := w ≪≫ e.symm
  have hg : g.hom ≫ π = L.blowupToBase ≫ I.blowupToBase := by
    rw [Iso.trans_hom,Iso.symm_hom,Category.assoc,← he,e.inv_hom_id_assoc]
    exact hw
  let l := r ≫ g.hom
  let f := g.inv ≫ L.blowupToBase
  have A : f ≫ I.blowupToBase = π := by
    unfold f
    rw [Category.assoc,← hg,g.inv_hom_id_assoc]
  have sq : IsPullback l (𝟙 _) f D.subschemeι :=
    b.of_iso (Iso.refl _) g (Iso.refl _) (Iso.refl _)
      (by simp [l]) (by simp) (by simp [f]) (by simp)
  have : IsClosedImmersion l := MorphismProperty.of_isPullback sq.flip inferInstance
  have h : l.ker = E := by
    rw [ker_eq_comap_of_isPullback _ sq,ker_subschemeι]
    exact (comap_comp I f I.blowupToBase).symm.trans (congrArg (comap I) A)
  obtain ⟨t,ht⟩ := subscheme_of_map l E h
  refine ⟨t,?_⟩
  have v : D.subschemeι = l ≫ f := (Category.id_comp _).symm.trans sq.w.symm
  rw [v,Category.assoc l,A,← Category.assoc,ht]
end

section
variable {n : ℕ} (K : Type u) [Field K] [IsAlgClosed K]
  [X.Over (Spec (.of K))] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]

theorem point_exceptional (x : X) (h : IsClosed ({x} : Set X))
    (I : X.IdealSheafData) (a : I = vanishingIdeal ⟨closure {x},isClosed_closure⟩) :
    let E := I.comap I.blowupToBase
    IsIntegral E.subscheme ∧
      SmoothOfRelativeDimension 1 (E.subschemeι ≫ I.blowupToBase ≫ X ↘ Spec (.of K)) := by
  rw [← Scheme.ker_fromSpecResidueField_eq_vanishingIdeal] at a
  subst I
  intro E
  let f := X ↘ Spec (.of K)
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsRegularLocalRing (X.presheaf.stalk x) := isRegularLocalRing_stalk_of_smooth f x
  have d := ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f 2).mp inferInstance).2 x h
  have : Etale (X.fromSpecResidueField x ≫ f) := by
    rw [← SpecMap_residueFieldIsoBase_inv f x h]
    infer_instance
  obtain ⟨e,he,-⟩ := exists_blowupExceptionalIsoProjectiveLine_of_closedPoint x h d
  refine ⟨AlgebraicGeometry.IsIntegral.of_isIso e.hom,?_⟩
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension 1) e.hom,
    ← Category.assoc e.hom E.subschemeι, he.w_assoc]
  have hs : SmoothOfRelativeDimension (1+0)
      ((projectiveLine (X.residueField x) ↘ Spec (.of (X.residueField x))) ≫
        X.fromSpecResidueField x ≫ f) := inferInstance
  exact hs
end

section
variable {n : ℕ}

/-- The exceptional component of a product along a separated centre
is exactly the exceptional component of that centre alone. -/
theorem exceptional_component (D : Fin n → X.IdealSheafData) (i : Fin n)
    (dis : ∀ j x, x ∈ (D i).support → x ∈ (D j).support → i = j)
    (π : Y ⟶ X) {P : X.IdealSheafData} (p : P = ∏ j, D j)
    (e : Y ≅ P.blowup) (he : e.hom ≫ P.blowupToBase = π) :
    let A := (D i).comap (D i).blowupToBase
    let E := (D i).comap π
    ∃ t : E.subscheme ≅ A.subscheme,
      t.hom ≫ A.subschemeι ≫ (D i).blowupToBase = E.subschemeι ≫ π := by
  have pe := p.trans (Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i)).symm
  clear p
  subst P
  apply untouched_exceptional _ _ _ _ e he
  intro x hx
  apply avoid_product
  intro j hj hy
  exact (Finset.mem_erase.mp hj).1 (dis j x hx hy).symm

variable (K : Type u) [Field K] [IsAlgClosed K]
  [X.Over (Spec (.of K))] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]

theorem ordinary_exceptional {D : Fin n → X.IdealSheafData} {T : BlowupTower X n Y}
    (ord : InOrder D T) (c : Fin n → X) (inj : Function.Injective c)
    (closed : ∀ i, IsClosed ({c i} : Set X))
    (reduced : ∀ i, D i = vanishingIdeal ⟨closure {c i},isClosed_closure⟩)
    [Y.Over (Spec (.of K))] [T.toBase.IsOver (Spec (.of K))] (i : Fin n) :
    let E := (D i).comap T.toBase
    IsIntegral E.subscheme ∧ SmoothOfRelativeDimension 1 (E.subscheme ↘ Spec (.of K)) := by
  intro E
  obtain ⟨e,he⟩ := ordered_product ord
  have d (j : Fin n) (x : X) (h : x ∈ (D i).support) (k : x ∈ (D j).support) :
      i = j :=
    inj (((point_support D c closed reduced i x).mp h).symm.trans
      ((point_support D c closed reduced j x).mp k))
  obtain ⟨t,ht⟩ := exceptional_component D i d T.toBase rfl e he
  obtain ⟨a,b⟩ := point_exceptional K (c i) (closed i) (D i) (reduced i)
  refine ⟨AlgebraicGeometry.IsIntegral.of_isIso t.inv,?_⟩
  rw [← comp_over E.subschemeι (Spec (.of K)),← comp_over T.toBase (Spec (.of K)),
    ← Category.assoc,← ht,Category.assoc]
  rw [MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension 1) t.hom,
    Category.assoc]
  exact b
end

section
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [Algebra (ResidueField R) R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  [X.Over (Spec (.of (ResidueField R)))] [IsAlgClosed (ResidueField R)]
  {V : Type u} [AddCommGroup V] [Module (ResidueField R) V] {n : ℕ}
  (T : BlowupTower (Proj (homogeneousSubmodule (ResidueField R) V)) n X)
  [T.toBase.IsOver (Spec (.of (ResidueField R)))]
  {Z : Scheme.{u}} [Z.Over (Spec (.of R))]
  (G : Z ⟶ Proj (homogeneousSubmodule (ResidueField R) V))
  (pb : IsPullback G (Z ↘ Spec (.of R))
    (Proj (homogeneousSubmodule (ResidueField R) V) ↘ Spec (.of (ResidueField R)))
    (Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R))))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) =
    Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R)))
  (split : closedPoint R ≫ Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R)) = 𝟙 _)
  (z : Fin n → (Spec (.of R) ⟶ Z)) [∀ i, IsClosedImmersion (z i)]
  (hz : ∀ i, z i ≫ Z ↘ Spec (.of R) = 𝟙 _)
  (o : Spec (.of (ResidueField R)))
  (dist : Function.Injective (fun i => z i (closedPoint R o)))
  {J : Z.IdealSheafData} (e : J = ∏ i, (z i).ker)
  {r : X ⟶ J.blowup}
  (sq : IsPullback r T.toBase J.blowupToBase (centralMap pb (closedPoint R) split))
  (B : Module.Basis (Fin 3) (ResidueField R) V)
  (q : Fin n → Fin 3 → ResidueField R)
  (norm : ∀ i, q i 0 = 1)
  (frame : Frame.Marking (ResidueField R) q)
  (u : Fin n → Fin 2 → maximalIdeal R)
  (inU : ∀ i, ⊤ ≤ (z i) ⁻¹ᵁ (G ⁻¹ᵁ chart B 0))
  (values : ∀ i k,
    evaluateOn (z i) _ (inU i) (G.app (chart B 0) (offset B (q i) k)) = (u i k : R))
  (order : InOrder (fun i => (z i).ker.comap (centralMap pb (closedPoint R) split)) T)

include base hz dist e sq norm values order in
/-- On the actual ordered tower no assumptions on the exceptional
divisors, their geometry or their marked classes are necessary. -/
theorem closed_ordered (par : SliceParameters frame.indices u) :
    IsRegularPointTower _ T ∧
    IsPullback r (X ↘ Spec (.of (ResidueField R)))
      (J.blowupToBase ≫ Z ↘ Spec (.of R)) (closedPoint R) ∧
    TowerMarks (ResidueField R) r T ∧
    Nonempty (FullMarkedSlice T (J.blowupToBase ≫ Z ↘ Spec (.of R)) r) := by
  let s := centralMap pb (closedPoint R) split
  have b₀ := centralMap_square pb (closedPoint R) split
  choose c hc hsc hker using fun i => graph_specializes b₀ (z i) (hz i) o
  have inj : Function.Injective c := by
    intro i j w
    exact dist ((hsc i).symm.trans ((congrArg s w).trans (hsc j)))
  let C := fun i => (z i).ker.comap s
  let E := fun i => (C i).comap T.toBase
  have fibre (i) : (z i).ker.comap (r ≫ J.blowupToBase) = E i := by
    rw [sq.w,comap_comp]
  have := Module.Finite.of_basis B
  have sm : SmoothOfRelativeDimension 2
      (Proj (homogeneousSubmodule (ResidueField R) V) ↘ Spec (.of (ResidueField R))) := by
    change SmoothOfRelativeDimension 2 (projToSpec (ResidueField R) V)
    simpa using smoothOfRelativeDimension_projToSpec (ResidueField R) B
  have tower := (ordered_points (ResidueField R) order c inj hc hker).1
  have h (i) := ordinary_exceptional (ResidueField R) order c inj hc hker i
  choose cartier classes using ordered_exceptional (line (ResidueField R) V) order
  exact ⟨tower,closed_sections T tower G pb base split z hz o dist e sq E fibre
    (fun i => (h i).1) (fun i => (h i).2) cartier classes B q norm frame u inU values par⟩
end

end
end EPI.Incidence.SurfaceTrace
