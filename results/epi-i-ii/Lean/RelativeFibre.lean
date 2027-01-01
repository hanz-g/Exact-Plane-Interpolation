import OrderedTower
import EPIPaperICommonNormalLocalPair093
import Mathlib.Algebra.MvPolynomial.Division
import EPINativeProductBlowupTower
import TauCeti.AlgebraicGeometry.Blowup.CenterFiber
import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic

/-! # Central fibre of the relative blow-up of the moving sections

On the relative affine chart the translated coordinates form a regular
pair over the local base. The exceptional curves are relative Cartier
divisors, so the universal property computes the special fibre without
any flatness assumption on the residue-field map. We obtain the marked
slice and its tower directly from the normalized points and parameters.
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
/-- Translating both affine coordinates by arbitrary scalars preserves
the polynomial algebra over the new base. -/
theorem free_translation (a : Fin 2 → R) :
    ∃ e : MvPolynomial (Fin 2) R ≃+* B,
      ∀ i, e (MvPolynomial.X i) = g (t i) - p (a i) := by
  let D := CommRingCat.of (MvPolynomial (Fin 2) R)
  let l : R ⟶ D := CommRingCat.ofHom MvPolynomial.C
  let x (i : Fin 2) : D := MvPolynomial.X i
  let y (i : Fin 2) : B := g (t i) - p (a i)
  obtain ⟨h,hh,ht⟩ := free D (j ≫ l) (fun i => x i + l (a i))
  let v : B ⟶ D := sq.desc h l hh
  let w : D ⟶ B := CommRingCat.ofHom (MvPolynomial.eval₂Hom p.hom y)
  have gv : g ≫ v = h := sq.inl_desc _ _ _
  have pv : p ≫ v = l := sq.inr_desc _ _ _
  have lw : l ≫ w = p := by
    ext r
    exact MvPolynomial.eval₂Hom_C _ _ _
  have vt (i) : v (g (t i)) = x i + l (a i) :=
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom gv) _).trans (ht i)
  have vp (r : R) : v (p r) = l r := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom pv) _
  have wl (r : R) : w (l r) = p r := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom lw) _
  have wx (i) : w (x i) = g (t i) - p (a i) := MvPolynomial.eval₂Hom_X' _ _ _
  have left : v.hom.comp w.hom = RingHom.id (MvPolynomial (Fin 2) R) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change v (w (l r)) = l r
      rw [wl,vp]
    · intro i
      change v (w (x i)) = x i
      rw [wx,map_sub,vt,vp,add_sub_cancel_right]
  have right : v ≫ w = 𝟙 B := by
    refine sq.hom_ext (gen B _ _ ?_ ?_) ?_
    · rw [← Category.assoc,sq.w,Category.assoc,← Category.assoc p,pv,lw,Category.comp_id,sq.w]
    · intro i
      change w (v (g (t i))) = g (t i)
      rw [vt,map_add,wx,wl,sub_add_cancel]
    · rw [← Category.assoc,pv,lw,Category.comp_id]
  exact ⟨RingEquiv.ofRingHom w.hom v.hom
    (congrArg CommRingCat.Hom.hom right) left,wx⟩
end

section
variable {R A : Type u} [CommRing R] [IsDomain R] [CommRing A]

theorem polynomial_pair (e : MvPolynomial (Fin 2) R ≃+* A) :
    IsWeaklyRegular A [e (MvPolynomial.X 0), e (MvPolynomial.X 1)] := by
  have : IsDomain A := Function.Injective.isDomain e.symm e.symm.injective
  let a := e (MvPolynomial.X 0)
  let b := e (MvPolynomial.X 1)
  have p : Prime a := (MulEquiv.prime_iff e).mpr MvPolynomial.prime_X
  let I : Ideal A := Ideal.span {a}
  have : I.IsPrime := (Ideal.span_singleton_prime p.ne_zero).mpr p
  have n : Ideal.Quotient.mk I b ≠ 0 := by
    let d := (MvPolynomial.eval (![0,1] : Fin 2 → R)).comp e.symm.toRingHom
    have hd : I ≤ RingHom.ker d := by
      unfold I
      rw [Ideal.span_singleton_le_iff_mem]
      simp [a,RingHom.mem_ker,d]
    intro h
    have w := hd ((Ideal.Quotient.eq_zero_iff_mem).mp h)
    simp [b,RingHom.mem_ker,d] at w
  refine pair_regular (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective a
    (fun _ _ h => mul_left_cancel₀ p.ne_zero h) ?_ b (fun _ _ h => mul_left_cancel₀ n h)
  exact Ideal.mk_ker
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
/-- Each section in the common chart is cut out there by a weakly
regular pair, including at the closed point of the local base. -/
theorem graph_regular [IsDomain R] :
    let U := G ⁻¹ᵁ chart B 0
    ∃ (a : IsAffineOpen U) (x y : Γ(X,U)),
      IsWeaklyRegular Γ(X,U) [x,y] ∧ Ideal.ofList [x,y] = z.ker.ideal ⟨U,a⟩ := by
  let U := chart B 0
  let W := G ⁻¹ᵁ U
  have a := isAffineOpen_chart B 0
  have : IsAffineHom G := MorphismProperty.of_isPullback b.flip inferInstance
  have w : IsAffineOpen W := a.preimage G
  let p := (X.baseRingToStructurePresheaf R).app (op W)
  let d := evaluateOn z W inU
  have sq : IsPushout (plane_ring B) (CommRingCat.ofHom (algebraMap K R)) (G.app U) p := by
    have r := isPushout_baseRingToStructurePresheaf_app_of_flat b
      a.isCompact a.isQuasiSeparated (W':=W) rfl
    rw [Scheme.Hom.app_eq_appLE G (U:=U)]
    exact r
  let t : Fin 2 → Γ(Proj (homogeneousSubmodule K V), U) := offset B 0
  let g := G.app U
  have ext := plane_ring_ext B (0 : Fin 3 → K)
  have k := section_kernel _ _ _ _ sq t ext d (evaluateOn_base z W inU hz)
  have free (D : CommRingCat.{u}) (l : CommRingCat.of K ⟶ D) (v : Fin 2 → D) :
      ∃ f : Γ(Proj (homogeneousSubmodule K V), U) ⟶ D,
        plane_ring B ≫ f = l ∧ ∀ i, f (t i) = v i := by
    let _ := l.hom.toAlgebra
    exact motion_evaluation B 0 v
  obtain ⟨e,he⟩ := free_translation _ _ _ _ sq t ext free (fun i => d (g (t i)))
  refine ⟨w,_,_,polynomial_pair e,?_⟩
  rw [evaluateOn_kernel z W inU w,he,he,k]
  apply congrArg (fun S : Set Γ(X,W) => Ideal.span S)
  ext x
  simp [g]
end

section
variable {R : Type u} [CommRing R] (z : Spec (.of R) ⟶ X)
  (U : X.Opens) (h : ⊤ ≤ z ⁻¹ᵁ U) (a : IsAffineOpen U)

/-- Evaluation on an affine open containing the entire image recovers
the original morphism. -/
theorem evaluateOn_recover :
    Spec.map (evaluateOn z U h) ≫ a.fromSpec = z := by
  have hv : Set.range z ⊆ Set.range a.fromSpec := by
    rw [a.range_fromSpec]
    rintro _ ⟨x,rfl⟩
    exact h (show x ∈ ⊤ from trivial)
  let k := IsOpenImmersion.lift a.fromSpec z hv
  have e : k ≫ a.fromSpec = z := IsOpenImmersion.lift_fac _ _ _
  have aux (v : Spec (.of R) ⟶ X) (hv : ⊤ ≤ v ⁻¹ᵁ U) (eq : k ≫ a.fromSpec = v) :
      evaluateOn v U hv = (Scheme.ΓSpecIso _).inv ≫ k.appTop ≫ (Scheme.ΓSpecIso _).hom := by
    subst v
    rw [evaluateOn,← Scheme.Hom.appLE_comp_appLE k a.fromSpec U ⊤ ⊤
      a.fromSpec_preimage_self.ge le_top,a.fromSpec_appLE_self]
    erw [Scheme.Hom.appLE_eq_app k (U:=⊤)]
    exact Category.assoc _ _ _
  have hk := aux _ h e
  suffices w : Spec.map (evaluateOn z U h) = k from (congrArg (· ≫ a.fromSpec) w).trans e
  apply AlgebraicGeometry.ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso _).inv,← Scheme.ΓSpecIso_inv_naturality,hk]
  simp

variable [IsClosedImmersion z] [X.Over (Spec (.of R))]
   (hz : z ≫ X ↘ Spec (.of R) = 𝟙 _)

include hz h in
theorem quotient_section :
    let I := z.ker.ideal ⟨U,a⟩
    ∃ e : Spec (.of (Γ(X,U) ⧸ I)) ≅ Spec (.of R),
      e.hom ≫ z = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ a.fromSpec := by
  intro I
  let d := evaluateOn z U h
  let p := (X.baseRingToStructurePresheaf R).app (op U)
  have surj : Function.Surjective d.hom := by
    intro r
    exact ⟨p r,DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (evaluateOn_base z U h hz)) r⟩
  have w : I = RingHom.ker d.hom := evaluateOn_kernel z U h a
  have ex : ∃ j : (Γ(X,U) ⧸ I) ≃+* R, ∀ x, j (Ideal.Quotient.mk I x) = d x := by
    rw [w]
    exact ⟨RingHom.quotientKerEquivOfSurjective surj,fun _ => rfl⟩
  obtain ⟨j,hj⟩ := ex
  let g := CommRingCat.ofHom j.toRingHom
  have : IsIso g := ⟨CommRingCat.ofHom j.symm.toRingHom,
    by ext x; exact j.symm_apply_apply x, by ext x; exact j.apply_symm_apply x⟩
  have hq : CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ g = d := by ext x; exact hj x
  refine ⟨(asIso (Spec.map g)).symm,?_⟩
  rw [Iso.symm_hom,Iso.inv_comp_eq,asIso_hom,← Category.assoc,← Spec.map_comp,hq]
  exact (evaluateOn_recover z U h a).symm
end

section
variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
  (z : Spec (.of R) ⟶ X) [IsClosedImmersion z]
  (hz : z ≫ X ↘ Spec (.of R) = 𝟙 _)
  {U : X.Opens} (h : ⊤ ≤ z ⁻¹ᵁ U)
  (a : IsAffineOpen U) {x y : Γ(X,U)}
  (reg : IsWeaklyRegular Γ(X,U) [x,y])
  (gen : Ideal.ofList [x,y] = z.ker.ideal ⟨U,a⟩)

include hz h reg gen in
/-- A regular pair cutting out the section gives a projective-line
exceptional scheme over the same base. -/
theorem smooth_section_exceptional :
    let E := z.ker.comap z.ker.blowupToBase
    SmoothOfRelativeDimension 1 (E.subschemeι ≫ z.ker.blowupToBase ≫ X ↘ Spec (.of R)) := by
  intro E
  obtain ⟨e,he⟩ := quotient_section z U h a hz
  let A := Γ(X,U) ⧸ z.ker.ideal ⟨U,a⟩
  let p := projectiveLine A ↘ Spec (.of A)
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (z.ker.ideal ⟨U,a⟩))) ≫ a.fromSpec
  obtain ⟨l,b⟩ : ∃ l, IsPullback l p z.ker.blowupToBase j :=
    ⟨_,isPullback_blowupChart_projectiveLine z.ker a reg gen⟩
  have c : IsPullback l (p ≫ e.hom) z.ker.blowupToBase z :=
    b.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      (by simp) (by simp) (by simp) (by rw [he]; simp [j])
  have : IsClosedImmersion l := MorphismProperty.of_isPullback c.flip inferInstance
  obtain ⟨w,hw⟩ := subscheme_of_map l E (ker_eq_comap_of_isPullback z c)
  rw [← hw,Category.assoc,c.w_assoc,hz,Category.comp_id]
  have : SmoothOfRelativeDimension (1+0) (p ≫ e.hom) := inferInstance
  rw [MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension 1) w.hom]
  exact this
end

section
variable {R : Type u} [CommRing R] [IsLocalRing R] [X.Over (Spec (.of R))]
    {n : ℕ} (z : Fin n → (Spec (.of R) ⟶ X)) [∀ i, IsClosedImmersion (z i)]
    (hz : ∀ i, z i ≫ X ↘ Spec (.of R) = 𝟙 _)
    (o : Spec (.of (ResidueField R)))
    (dist : Function.Injective (fun i => z i (Nested.closedPoint R o)))

include hz dist in
/-- Over a local base, disjointness of the closed sections can be
tested on the closed fibre. -/
theorem section_disjoint (i j : Fin n) (x : X) (hi : x ∈ (z i).ker.support)
    (hj : x ∈ (z j).ker.support) : i = j := by
  have hd (a) : ((z a).ker.support : Set X) = Set.range (z a) := by
    rw [Scheme.Hom.support_ker,(z a).isClosedEmbedding.isClosed_range.closure_eq]
  obtain ⟨u,rfl⟩ : x ∈ Set.range (z i) := by rw [← hd]; exact hi
  have h : z i u ∈ Set.range (z j) := by rw [← hd]; exact hj
  have e : Nested.closedPoint R o = IsLocalRing.closedPoint R := by
    rw [Subsingleton.elim o (IsLocalRing.closedPoint (ResidueField R))]
    exact IsLocalRing.comap_closedPoint (residue R)
  have a : z i (Nested.closedPoint R o) ∈ Set.range (z j) := by
    rw [e]
    exact (IsLocalRing.specializes_closedPoint u).mem_closed
      ((z j).isClosedEmbedding.isClosed_range.preimage (z i).continuous) h
  obtain ⟨v,hv⟩ := a
  have w := congrArg (fun y : X => (X ↘ Spec (.of R)) y) hv
  change (X ↘ Spec (.of R)) (z j v) = (X ↘ Spec (.of R)) (z i (Nested.closedPoint R o)) at w
  rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,hz,hz] at w
  change v = Nested.closedPoint R o at w
  exact dist (hv.symm.trans (congrArg (z j) w))
end

section
variable {R K : Type u} [CommRing R] [IsLocalRing R] [Field K]
   {V : Type u} [AddCommGroup V] [Module K V]

/-- Any single section into the plane over a local base is contained
in one affine chart. The chart is allowed to depend on the section. -/
theorem section_in_chart (B : Basis (Fin 3) K V)
    (v : Spec (.of R) ⟶ Proj (homogeneousSubmodule K V)) :
    ∃ A : Basis (Fin 3) K V, ⊤ ≤ v ⁻¹ᵁ chart A 0 := by
  let x := v (IsLocalRing.closedPoint R)
  have h : x ∈ ⨆ a, chart B a := by rw [iSup_chart]; trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  let A := B.reindex (Equiv.swap 0 i)
  have e : chart A 0 = chart B i := by
    simp [A,chart]
  refine ⟨A,?_⟩
  rw [e]
  exact (Scheme.preimage_eq_top_of_closedPoint_mem v hi).ge
end

section
variable {R K : Type u} [CommRing R] [Field K] [Algebra K R]
   {V : Type u} [AddCommGroup V] [Module K V]
   (hV : Module.finrank K V = 3) [X.Over (Spec (.of R))]
   (G : X ⟶ Proj (homogeneousSubmodule K V))
   (b : IsPullback G (X ↘ Spec (.of R))
     (Proj (homogeneousSubmodule K V) ↘ Spec (.of K))
     (Spec.map (CommRingCat.ofHom (algebraMap K R))))
   [IsLocalRing R] [IsDomain R] {n : ℕ}
   (z : Fin n → (Spec (.of R) ⟶ X)) [∀ i, IsClosedImmersion (z i)]
   (hz : ∀ i, z i ≫ X ↘ Spec (.of R) = 𝟙 _)
   (o : Spec (.of (ResidueField R)))
   (dist : Function.Injective (fun i => z i (Nested.closedPoint R o)))
   {J : X.IdealSheafData} (e : J = ∏ i, (z i).ker)

include hV b hz dist e in
theorem relative_graph_exceptional (i : Fin n) :
    ((z i).ker.comap J.blowupToBase).IsRelativeEffectiveCartier
      (J.blowupToBase ≫ X ↘ Spec (.of R)) := by
  have := Module.finite_of_finrank_eq_succ hV
  refine ⟨factor_cartier (D:=fun i => (z i).ker) e i,?_⟩
  obtain ⟨w,hw⟩ := exceptional_component (fun j => (z j).ker) i
    (section_disjoint z hz o dist i) J.blowupToBase e (Iso.refl _) (Category.id_comp _)
  obtain ⟨B,hB⟩ := section_in_chart (Module.finBasisOfFinrankEq K V hV) (z i ≫ G)
  change ⊤ ≤ (z i) ⁻¹ᵁ (G ⁻¹ᵁ chart B 0) at hB
  obtain ⟨a,x,y,reg,gen⟩ := graph_regular B G b (z i) (hz i) hB
  have h := smooth_section_exceptional (z i) (hz i) hB a reg gen
  have := SmoothOfRelativeDimension.smooth 1
    (((z i).ker.comap (z i).ker.blowupToBase).subschemeι ≫
      (z i).ker.blowupToBase ≫ X ↘ Spec (.of R))
  rw [← Category.assoc,← hw,Category.assoc,Category.assoc]
  infer_instance
end

section
variable {Z S L : Scheme.{u}} {n : ℕ} (D : Fin n → Z.IdealSheafData)
    {J : Z.IdealSheafData} (eq : J = ∏ i, D i)
    {p : Z ⟶ S} {q : Y ⟶ L} {t : L ⟶ S} {s : Y ⟶ Z} (b : IsPullback s q p t)
    (rel : ∀ i, ((D i).comap J.blowupToBase).IsRelativeEffectiveCartier (J.blowupToBase ≫ p))

include b rel eq in
/-- Base change of a product blow-up when its individual exceptional
ideals are relative Cartier divisors. The base change need not be flat. -/
theorem ordered_base_change (T : BlowupTower Y n X)
    (order : InOrder (fun i => (D i).comap s) T) :
    ∃ r : X ⟶ J.blowup, IsPullback r T.toBase J.blowupToBase s := by
  let a := pullback.fst J.blowupToBase s
  let c := pullback.snd J.blowupToBase s
  have h : IsPullback a c J.blowupToBase s := IsPullback.of_hasPullback _ _
  have h' := h.paste_vert b
  have cart : ((J.comap s).comap c).IsEffectiveCartier := by
    rw [← comap_comp,← h.w,comap_comp]
    have k : J.comap J.blowupToBase = ∏ i, (D i).comap J.blowupToBase :=
      (congrArg (fun I : Z.IdealSheafData => I.comap J.blowupToBase) eq).trans
        (comap_prod _ _ _)
    rw [k,comap_prod]
    exact TauCeti.isEffectiveCartier_prod fun i _ =>
      ((rel i).comap_of_isPullback h').isEffectiveCartier
  obtain ⟨f,hf,hc⟩ := cartier_base_change h cart
  obtain ⟨e,he⟩ : ∃ e : X ≅ (J.comap s).blowup, e.hom ≫ (J.comap s).blowupToBase = T.toBase := by
    rw [eq,comap_prod]
    exact ordered_product order
  let d := asIso f ≪≫ e.symm
  have hd : c = d.hom ≫ T.toBase := by
    rw [Iso.trans_hom,Iso.symm_hom,asIso_hom,Category.assoc,← he,e.inv_hom_id_assoc,hc]
  refine ⟨d.inv ≫ a,h.of_iso d (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · simp
  · rw [Iso.refl_hom,Category.comp_id,hd]
  · simp
  · simp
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
  (B : Module.Basis (Fin 3) (ResidueField R) V)
  (q : Fin n → Fin 3 → ResidueField R)
  (norm : ∀ i, q i 0 = 1)
  (frame : Frame.Marking (ResidueField R) q)
  (u : Fin n → Fin 2 → maximalIdeal R)
  (inU : ∀ i, ⊤ ≤ (z i) ⁻¹ᵁ (G ⁻¹ᵁ chart B 0))
  (values : ∀ i k,
    evaluateOn (z i) _ (inU i) (G.app (chart B 0) (offset B (q i) k)) = (u i k : R))
  (order : InOrder (fun i => (z i).ker.comap (centralMap pb (closedPoint R) split)) T)

include base hz dist e norm values order in
/-- The central fibre square is automatic for the ordered point tower. -/
theorem ordered_graph_slice (par : SliceParameters frame.indices u) :
    ∃ r : X ⟶ J.blowup,
    IsPullback r T.toBase J.blowupToBase (centralMap pb (closedPoint R) split) ∧
    IsRegularPointTower _ T ∧
    IsPullback r (X ↘ Spec (.of (ResidueField R)))
      (J.blowupToBase ≫ Z ↘ Spec (.of R)) (closedPoint R) ∧
    TowerMarks (ResidueField R) r T ∧
    Nonempty (FullMarkedSlice T (J.blowupToBase ≫ Z ↘ Spec (.of R)) r) := by
  have b := centralMap_square pb (closedPoint R) split
  have hV : Module.finrank (ResidueField R) V = 3 := by
    simpa using Module.finrank_eq_card_basis B
  obtain ⟨r,sq⟩ := ordered_base_change (fun i => (z i).ker) e b
    (relative_graph_exceptional hV G pb z hz o dist e) T order
  exact ⟨r,sq,closed_ordered T G pb base split z hz o dist e sq B q norm frame u inU values order par⟩
end

section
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
  (split : closedPoint R ≫ Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R)) = 𝟙 _)
  (o : Spec (.of (ResidueField R)))
  (B : Module.Basis (Fin 3) (ResidueField R) V)
  (q : Fin n → Fin 3 → ResidueField R)
  (norm : ∀ i, q i 0 = 1)
  (frame : Frame.Marking (ResidueField R) q)
  (u : Fin n → Fin 2 → maximalIdeal R)
  (inj : Function.Injective q)

set_option maxHeartbeats 600000 in
include base norm inj in
/-- Build the central marked surface, ordered blow-up tower, relative
product blow-up and fibre identification from the normalized configuration
and its moving parameters. No tower, marked lift or chart data on the
blown-up surfaces are supplied. -/
theorem construct_fixed_slice (par : SliceParameters frame.indices u) :
    ∃ z : Fin n → (Spec (.of R) ⟶ Z),
      (∀ i, IsClosedImmersion (z i)) ∧
      (∀ i, z i ≫ Z ↘ Spec (.of R) = 𝟙 _) ∧
      Function.Injective (fun i => z i (closedPoint R o)) ∧
      (∀ i, ∃ h : ⊤ ≤ (z i) ⁻¹ᵁ (G ⁻¹ᵁ chart B 0),
        ∀ k, evaluateOn (z i) _ h (G.app (chart B 0) (offset B (q i) k)) = (u i k : R)) ∧
      let J := ∏ i, (z i).ker
      ∃ (X : Scheme.{u}) (T : BlowupTower (Proj (homogeneousSubmodule (ResidueField R) V)) n X)
        (_ : X.Over (Spec (.of (ResidueField R)))) (_ : T.toBase.IsOver (Spec (.of (ResidueField R)))),
        InOrder (fun i => (z i).ker.comap (centralMap pb (closedPoint R) split)) T ∧
        ∃ r : X ⟶ J.blowup,
        IsPullback r T.toBase J.blowupToBase (centralMap pb (closedPoint R) split) ∧
        IsRegularPointTower _ T ∧
        IsPullback r (X ↘ Spec (.of (ResidueField R)))
          (J.blowupToBase ≫ Z ↘ Spec (.of R)) (closedPoint R) ∧
        TowerMarks (ResidueField R) r T ∧
        Nonempty (FullMarkedSlice T (J.blowupToBase ≫ Z ↘ Spec (.of R)) r) := by
  choose z ci hz hv using fun i => translated_point B (q i) (fun k => (u i k : R)) G pb
  have : ∀ i, IsClosedImmersion (z i) := ci
  choose h v w using hv
  have distinct := distinct_specializations z hz o split q norm inj u (G ⁻¹ᵁ chart B 0)
    (fun k => G.app _ (ratio B 0 k.succ le_rfl)) h w
  refine ⟨z,ci,hz,distinct,fun i => ⟨h i,v i⟩,?_⟩
  intro J
  obtain ⟨X,T,ord⟩ := exists_ordered (fun i => (z i).ker.comap (centralMap pb (closedPoint R) split))
  let : X.Over (Spec (.of (ResidueField R))) :=
    ⟨T.toBase ≫ Proj (homogeneousSubmodule (ResidueField R) V) ↘ Spec (.of (ResidueField R))⟩
  have : T.toBase.IsOver (Spec (.of (ResidueField R))) := ⟨rfl⟩
  exact ⟨X,T,inferInstance,inferInstance,ord,
    ordered_graph_slice T G pb base split z hz o distinct rfl B q norm frame u h v ord par⟩
end

end
end EPI.Incidence.SurfaceTrace
