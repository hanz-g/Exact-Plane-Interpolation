import EPIPaperICommonSymmetricOpenMatchedExtension

/-! Nonvanishing of a pair of polynomial sections persists along the parameter line by properness -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Scheme.Modules IsLocalRing
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry Polynomial
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
open Hartogs
attribute [local instance] Hartogs.over openAlgebra globalSectionsBaseModule
attribute [local instance 2100] Field.toCommRing
open Filter
variable {ι : Type v}


section
/-! A nonempty open of the parameter line excludes only finitely many scalars -/
abbrev parameterSpace (K : Type u) [Field K] : Scheme.{u} := Spec (.of K[X])

def atScalar (a : K) : Spec (.of K) ⟶ parameterSpace K :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))

def valuePoint (a : K) : parameterSpace K := atScalar a (closedPoint K)

theorem value_basic (f : K[X]) (a : K) :
    valuePoint a ∈ PrimeSpectrum.basicOpen f ↔ f.eval a ≠ 0 := by
  change f.eval a ∉ (closedPoint K).asIdeal ↔ _
  constructor
  · exact fun e h => e (h.symm ▸ (closedPoint K).asIdeal.zero_mem)
  · exact fun h e => (closedPoint K).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ e (isUnit_iff_ne_zero.mpr h))

theorem open_on_line {O : Set (parameterSpace K)} (o : IsOpen O)
    {a : K} (h : valuePoint a ∈ O) : ∀ᶠ t : K in cofinite, valuePoint t ∈ O := by
  obtain ⟨_,⟨f,rfl⟩,u,s⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h o
  have d := (value_basic f a).mp u
  have e : f ≠ 0 := fun b => d (by rw [b, Polynomial.eval_zero])
  exact (Polynomial.finite_setOfPred_isRoot e).subset fun x hx => by
    by_contra n
    exact hx (s ((value_basic f x).mpr n))
end

section
/-! Fibrewise open conditions on a proper scheme over the line -/
theorem proper_open_test (q : Y ⟶ parameterSpace K) [UniversallyClosed q]
    (W : Y.Opens) {a : K} (w : ∀ y : Y, q y = valuePoint a → y ∈ W) :
    ∀ᶠ t : K in cofinite, ∀ y : Y, q y = valuePoint t → y ∈ W := by
  have o := (q.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl
  have h : valuePoint a ∈ (q '' (W : Set Y)ᶜ)ᶜ := by
    rintro ⟨y,d,e⟩
    exact d (w y e)
  filter_upwards [open_on_line o h] with t e y b
  by_contra n
  exact e ⟨y,n,b⟩

def groundLine (K : Type u) [Field K] : parameterSpace K ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X]))

/-- The predicate can be checked on arbitrary scheme points, even over a nonclosed field. -/
theorem spread_off_zero (f : X ⟶ Spec (.of K)) [IsProper f] (F : K → X → Prop)
    (W : (Limits.pullback f (groundLine K)).Opens)
    (w : ∀ t (b : ↥(Limits.pullback f (groundLine K))),
      (Limits.pullback.snd f (groundLine K)) b = valuePoint t →
        (b ∈ W ↔ F t ((Limits.pullback.fst f (groundLine K)) b)))
    {a : K} (h : ∀ x, F a x) : ∀ᶠ t : K in cofinite, ∀ x, F t x := by
  filter_upwards [proper_open_test (Limits.pullback.snd f (groundLine K)) W
    (a:=a) (fun b z => (w a b z).mpr (h _))] with t s x
  obtain ⟨b,y,z⟩ := Scheme.Pullback.exists_preimage_pullback (f:=f) (g:=groundLine K)
    x (valuePoint t) (Subsingleton.elim _ _)
  exact y ▸ (w t b z).mp (s b z)
end

section
/-! A polynomial evaluated at a scalar agrees with its pulled-back constant on that fibre -/
def readPoly (q : Y ⟶ parameterSpace K) : K[X] →+* Γ(Y,⊤) :=
  ((Scheme.ΓSpecIso (.of K[X])).inv ≫ q.appTop).hom

theorem readPoly_vanish (q : Y ⟶ parameterSpace K) {y : Y} {t : K} (e : q y = valuePoint t)
    (f : K[X]) (h : f.eval t = 0) : y ∉ Y.basicOpen (readPoly q f) := by
  let r := (Scheme.ΓSpecIso (.of K[X])).inv f
  have z : (atScalar t).appTop r = 0 := by
    change ((Scheme.ΓSpecIso (.of K[X])).inv ≫
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t))).appTop) f = _
    rw [← Scheme.ΓSpecIso_inv_naturality,CommRingCat.comp_apply]
    change (Scheme.ΓSpecIso (.of K)).inv (f.eval t) = _
    rw [h,map_zero]
  change y ∉ Y.basicOpen (q.appTop r)
  rw [← q.preimage_basicOpen_top]
  change q y ∉ (parameterSpace K).basicOpen r
  rw [e]
  change closedPoint K ∉ (atScalar t) ⁻¹ᵁ (parameterSpace K).basicOpen r
  rw [(atScalar t).preimage_basicOpen_top,z,Scheme.basicOpen_zero]
  exact id
end

section
/-! Two polynomial sums of line sections agree on the fibre if their coefficients agree there -/
variable (L : InvertibleSheaf X) (x : X)

theorem fibrewise_sum (J : Finset ι) (s : ι → Γ(L.obj,⊤)) (u v : ι → Γ(X,⊤))
    (h : ∀ i, x ∉ X.basicOpen (u i - v i)) :
    x ∈ L.obj.nonvanishingLocus (∑ i ∈ J, u i • s i) →
      x ∈ L.obj.nonvanishingLocus (∑ i ∈ J, v i • s i) := by
  classical
  let z := fun i => (u i - v i) • s i
  have vanish (I : Finset ι) : x ∉ L.obj.nonvanishingLocus (∑ i ∈ I, z i) := by
    induction I using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,nonvanishingLocus_zero]
      exact id
    | @insert a I ha ih =>
      rw [Finset.sum_insert ha]
      intro e
      rcases nonvanishingLocus_add_le _ _ e with m | m
      · dsimp [z] at m
        rw [nonvanishingLocus_smul] at m
        exact h a m.1
      · exact ih m
  have d : (∑ i ∈ J, z i) + (∑ i ∈ J, v i • s i) = ∑ i ∈ J, u i • s i := by
    simp only [z,sub_smul,Finset.sum_sub_distrib,sub_add_cancel]
  rw [← d]
  intro e
  exact (show _ ∨ _ from nonvanishingLocus_add_le _ _ e).resolve_left (vanish J)

theorem same_values (J : Finset ι) (s : ι → Γ(L.obj,⊤)) (u v : ι → Γ(X,⊤))
    (h : ∀ i, x ∉ X.basicOpen (u i - v i)) :
    x ∈ L.obj.nonvanishingLocus (∑ i ∈ J, u i • s i) ↔
      x ∈ L.obj.nonvanishingLocus (∑ i ∈ J, v i • s i) := by
  refine ⟨fibrewise_sum L x J s u v h,fibrewise_sum L x J s v u ?_⟩
  intro i
  rw [← neg_sub (u i),← neg_one_mul,Scheme.basicOpen_mul]
  exact fun e => h i e.2
end

section
/-! Scalar coefficients on a product are pulled back from either factor -/
variable [X.Over (Spec (.of K))]
variable (p : Y ⟶ X) (q : Y ⟶ parameterSpace K)
theorem read_constant (d : p ≫ (X ↘ Spec (.of K)) = q ≫ groundLine K) (a : K) :
    p.appTop (baseRingToGlobalSections K X a) = readPoly q (Polynomial.C a) := by
  rw [baseRingToGlobalSections_apply]
  let c := CommRingCat.ofHom (Polynomial.C : K →+* K[X])
  have e : (Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫ p.appTop =
      c ≫ (Scheme.ΓSpecIso (.of K[X])).inv ≫ q.appTop := by
    rw [← Scheme.Hom.comp_appTop,d,Scheme.Hom.comp_appTop]
    change (Scheme.ΓSpecIso (.of K)).inv ≫ (Spec.map c).appTop ≫ _ = _
    rw [← Category.assoc,← Scheme.ΓSpecIso_inv_naturality c,Category.assoc]
  exact ConcreteCategory.congr_hom e a

theorem agrees_on_fibre (d : p ≫ (X ↘ Spec (.of K)) = q ≫ groundLine K)
    (y : Y) (t : K) (e : q y = valuePoint t) (f : K[X]) :
    y ∉ Y.basicOpen (readPoly q f - p.appTop (baseRingToGlobalSections K X (f.eval t))) := by
  rw [read_constant p q d,← map_sub]
  exact readPoly_vanish q e _ (by rw [Polynomial.eval_sub,Polynomial.eval_C,sub_self])
end

section
/-! A single open of the product reads the nonvanishing of polynomial combinations in every fibre -/
variable [X.Over (Spec (.of K))]
  (p : Y ⟶ X) (q : Y ⟶ parameterSpace K) (L N : InvertibleSheaf X)


theorem section_open (d : p ≫ (X ↘ Spec (.of K)) = q ≫ groundLine K)
    (J : Finset ι) (s : ι → Γ(L.obj,⊤)) (u : ι → K[X]) :
    ∃ W : Y.Opens, ∀ t (y : Y), q y = valuePoint t →
      (y ∈ W ↔ p y ∈ L.obj.nonvanishingLocus (∑ i ∈ J, (u i).eval t • s i)) := by
  let M := (InvertibleSheaf.pullback p).obj L
  let b := p.pullbackSectionsLE L.obj ⊤ ⊤ p.preimage_top.ge
  let v := fun i => b (s i)
  refine ⟨M.obj.nonvanishingLocus (∑ i ∈ J, readPoly q (u i) • v i),?_⟩
  intro t y h
  let a := fun i => p.appTop (baseRingToGlobalSections K X ((u i).eval t))
  have e : b (∑ i ∈ J, (u i).eval t • s i) = ∑ i ∈ J, a i • v i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [base_smul_globalSections K X L.obj,b.map_smulₛₗ]
    have t' : p.appLE ⊤ ⊤ p.preimage_top.ge = p.appTop := p.appLE_eq_app
    exact congrArg (fun z : Γ(Y,⊤) => z • v i) (ConcreteCategory.congr_hom t' _)
  have l := same_values M y J v (fun i => readPoly q (u i)) a
    (fun i => agrees_on_fibre p q d y t h (u i))
  refine l.trans ((congrArg (fun z : Γ(M.obj,⊤) => y ∈ M.obj.nonvanishingLocus z) e.symm).to_iff.trans ?_)
  exact (congrArg (fun U : Y.Opens => y ∈ U)
    (p.nonvanishingLocus_pullbackSectionsLE_top (M:=L.obj)
      (∑ i ∈ J, (u i).eval t • s i))).to_iff
end

section
/-! Properness alone keeps two varying line sections free of common zeros on a nonempty open -/
variable [X.Over (Spec (.of K))]
  (p : Y ⟶ X) (q : Y ⟶ parameterSpace K) (L N : InvertibleSheaf X)


/-- Polynomial dependence in a vector space without choosing coordinates or assuming finiteness. -/
def polyPath {B : Type v} [AddCommGroup B] [Module K B] (s : K → B) : Prop :=
  ∃ (n : ℕ) (b : Fin n → B) (u : Fin n → K[X]),
    ∀ t, s t = ∑ i, (u i).eval t • b i

theorem section_path_open (d : p ≫ (X ↘ Spec (.of K)) = q ≫ groundLine K)
    (s : K → Γ(L.obj,⊤)) (u : polyPath s) :
    ∃ W : Y.Opens, ∀ t (y : Y), q y = valuePoint t →
      (y ∈ W ↔ p y ∈ L.obj.nonvanishingLocus (s t)) := by
  obtain ⟨n,b,v,g⟩ := u
  obtain ⟨W,w⟩ := section_open p q L d Finset.univ b v
  exact ⟨W,fun t y h => by rw [g t]; exact w t y h⟩

theorem cover_on_line [IsProper (X ↘ Spec (.of K))]
    (s : K → Γ(L.obj,⊤)) (r : K → Γ(N.obj,⊤))
    (u : polyPath s) (v : polyPath r) {a : K}
    (h : ∀ x : X, x ∈ L.obj.nonvanishingLocus (s a) ∨ x ∈ N.obj.nonvanishingLocus (r a)) :
    ∀ᶠ t : K in cofinite, ∀ x : X,
      x ∈ L.obj.nonvanishingLocus (s t) ∨ x ∈ N.obj.nonvanishingLocus (r t) := by
  let f := X ↘ Spec (.of K)
  let p₀ := Limits.pullback.fst f (groundLine K)
  let q₀ := Limits.pullback.snd f (groundLine K)
  have c : p₀ ≫ f = q₀ ≫ groundLine K := Limits.pullback.condition
  obtain ⟨U,g⟩ := section_path_open p₀ q₀ L c s u
  obtain ⟨V,k⟩ := section_path_open p₀ q₀ N c r v
  exact spread_off_zero f (fun t x => x ∈ L.obj.nonvanishingLocus (s t) ∨
    x ∈ N.obj.nonvanishingLocus (r t)) (U ⊔ V)
    (fun t y e => or_congr (g t y e) (k t y e)) h
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
