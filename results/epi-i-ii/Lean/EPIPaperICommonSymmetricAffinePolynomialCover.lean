import EPIPaperICommonSymmetricOpennessOnLine

/-! A principal affine neighbourhood with no common zero, by properness over an arbitrary field -/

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
variable {σ : Type}
open scoped Topology

section
/-! The Zariski neighbourhood filter for tuples of scalars, with its principal-open criterion -/
namespace AffineParameters

abbrev space (σ : Type) (K : Type u) [Field K] : Scheme.{u} :=
  Spec (.of (MvPolynomial σ K))

def atTuple (a : σ → K) : Spec (.of K) ⟶ space σ K :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))

def point (a : σ → K) : space σ K := atTuple a (closedPoint K)

/-- Neighbourhoods for the topology induced by Spec K[tᵢ] on the tuples over K. -/
def around (a : σ → K) : Filter (σ → K) := Filter.comap point (𝓝 (point a))

theorem basic (f : MvPolynomial σ K) (a : σ → K) :
    point a ∈ PrimeSpectrum.basicOpen f ↔ MvPolynomial.eval a f ≠ 0 := by
  change MvPolynomial.eval a f ∉ (closedPoint K).asIdeal ↔ _
  constructor
  · exact fun e h => e (h.symm ▸ (closedPoint K).asIdeal.zero_mem)
  · exact fun h e => (closedPoint K).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ e (isUnit_iff_ne_zero.mpr h))

theorem open_around {O : Set (space σ K)} (o : IsOpen O)
    {a : σ → K} (h : point a ∈ O) : ∀ᶠ t in around a, point t ∈ O :=
  Filter.preimage_mem_comap (o.mem_nhds h)

theorem principal {F : (σ → K) → Prop} {a : σ → K} :
    (∀ᶠ t in around a, F t) ↔
      ∃ f : MvPolynomial σ K, MvPolynomial.eval a f ≠ 0 ∧
        ∀ t, MvPolynomial.eval t f ≠ 0 → F t := by
  constructor
  · rintro ⟨U,h,s⟩
    obtain ⟨O,w,o,m⟩ := mem_nhds_iff.mp h
    obtain ⟨_,⟨f,rfl⟩,u,j⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open m o
    exact ⟨f,(basic f a).mp u,fun t e => s (w (j ((basic f t).mpr e)))⟩
  rintro ⟨f,w,h⟩
  filter_upwards [open_around (PrimeSpectrum.basicOpen f).isOpen ((basic f a).mpr w)] with t k
  exact h t ((basic f t).mp k)
end AffineParameters
end

section
/-! Closed projection from a proper curve times an affine parameter space -/
namespace AffineParameters
theorem uniform_open (q : Y ⟶ space σ K) [UniversallyClosed q]
    (W : Y.Opens) {a : σ → K} (w : ∀ y : Y, q y = point a → y ∈ W) :
    ∀ᶠ t : σ → K in around a, ∀ y : Y, q y = point t → y ∈ W := by
  have o := (q.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl
  have h : point a ∈ (q '' (W : Set Y)ᶜ)ᶜ := by
    rintro ⟨y,d,e⟩
    exact d (w y e)
  filter_upwards [open_around o h] with t e y b
  by_contra n
  exact e ⟨y,n,b⟩

def ground (σ : Type) (K : Type u) [Field K] : space σ K ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* (MvPolynomial σ K)))

/-- The predicate can be checked on arbitrary scheme points, even over a nonclosed field. -/
theorem spread (f : X ⟶ Spec (.of K)) [IsProper f] (F : (σ → K) → X → Prop)
    (W : (Limits.pullback f (ground σ K)).Opens)
    (w : ∀ t (b : ↥(Limits.pullback f (ground σ K))),
      (Limits.pullback.snd f (ground σ K)) b = point t →
        (b ∈ W ↔ F t ((Limits.pullback.fst f (ground σ K)) b)))
    {a : σ → K} (h : ∀ x, F a x) : ∀ᶠ t : σ → K in around a, ∀ x, F t x := by
  filter_upwards [uniform_open (Limits.pullback.snd f (ground σ K)) W
    (a:=a) (fun b z => (w a b z).mpr (h _))] with t s x
  obtain ⟨b,y,z⟩ := Scheme.Pullback.exists_preimage_pullback (f:=f) (g:=ground σ K)
    x (point t) (Subsingleton.elim _ _)
  exact y ▸ (w t b z).mp (s b z)
end AffineParameters
end

section
/-! Coefficient specialization on every fibre of the product over a field -/
namespace AffineParameters
def read (q : Y ⟶ space σ K) : (MvPolynomial σ K) →+* Γ(Y,⊤) :=
  ((Scheme.ΓSpecIso (.of (MvPolynomial σ K))).inv ≫ q.appTop).hom

theorem read_vanish (q : Y ⟶ space σ K) {y : Y} {t : σ → K} (e : q y = point t)
    (f : (MvPolynomial σ K)) (h : MvPolynomial.eval t f = 0) : y ∉ Y.basicOpen (read q f) := by
  let r := (Scheme.ΓSpecIso (.of (MvPolynomial σ K))).inv f
  have z : (atTuple t).appTop r = 0 := by
    change ((Scheme.ΓSpecIso (.of (MvPolynomial σ K))).inv ≫
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval t))).appTop) f = _
    rw [← Scheme.ΓSpecIso_inv_naturality,CommRingCat.comp_apply]
    change (Scheme.ΓSpecIso (.of K)).inv (MvPolynomial.eval t f) = _
    rw [h,map_zero]
  change y ∉ Y.basicOpen (q.appTop r)
  rw [← q.preimage_basicOpen_top]
  change q y ∉ (space σ K).basicOpen r
  rw [e]
  change closedPoint K ∉ (atTuple t) ⁻¹ᵁ (space σ K).basicOpen r
  rw [(atTuple t).preimage_basicOpen_top,z,Scheme.basicOpen_zero]
  exact id

/- Scalar coefficients on a product are pulled back from either factor -/
variable [X.Over (Spec (.of K))]
variable (p : Y ⟶ X) (q : Y ⟶ space σ K)
theorem readScalar (d : p ≫ (X ↘ Spec (.of K)) = q ≫ ground σ K) (a : K) :
    p.appTop (baseRingToGlobalSections K X a) = read q (MvPolynomial.C a) := by
  rw [baseRingToGlobalSections_apply]
  let c := CommRingCat.ofHom (MvPolynomial.C : K →+* (MvPolynomial σ K))
  have e : (Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫ p.appTop =
      c ≫ (Scheme.ΓSpecIso (.of (MvPolynomial σ K))).inv ≫ q.appTop := by
    rw [← Scheme.Hom.comp_appTop,d,Scheme.Hom.comp_appTop]
    change (Scheme.ΓSpecIso (.of K)).inv ≫ (Spec.map c).appTop ≫ _ = _
    rw [← Category.assoc,← Scheme.ΓSpecIso_inv_naturality c,Category.assoc]
  exact ConcreteCategory.congr_hom e a

theorem agrees (d : p ≫ (X ↘ Spec (.of K)) = q ≫ ground σ K)
    (y : Y) (t : σ → K) (e : q y = point t) (f : (MvPolynomial σ K)) :
    y ∉ Y.basicOpen (read q f - p.appTop (baseRingToGlobalSections K X (MvPolynomial.eval t f))) := by
  rw [readScalar p q d,← map_sub]
  exact read_vanish q e _ (by rw [map_sub,MvPolynomial.eval_C,sub_self])
end AffineParameters
end

section
/-! A single open on the product reads each family of polynomial combinations -/
namespace AffineParameters
variable [X.Over (Spec (.of K))]
  (p : Y ⟶ X) (q : Y ⟶ space σ K) (L N : InvertibleSheaf X)


theorem sectionOpen (d : p ≫ (X ↘ Spec (.of K)) = q ≫ ground σ K)
    (J : Finset ι) (s : ι → Γ(L.obj,⊤)) (u : ι → (MvPolynomial σ K)) :
    ∃ W : Y.Opens, ∀ t (y : Y), q y = point t →
      (y ∈ W ↔ p y ∈ L.obj.nonvanishingLocus (∑ i ∈ J, MvPolynomial.eval t (u i) • s i)) := by
  let M := (InvertibleSheaf.pullback p).obj L
  let b := p.pullbackSectionsLE L.obj ⊤ ⊤ p.preimage_top.ge
  let v := fun i => b (s i)
  refine ⟨M.obj.nonvanishingLocus (∑ i ∈ J, read q (u i) • v i),?_⟩
  intro t y h
  let a := fun i => p.appTop (baseRingToGlobalSections K X (MvPolynomial.eval t (u i)))
  have e : b (∑ i ∈ J, MvPolynomial.eval t (u i) • s i) = ∑ i ∈ J, a i • v i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [base_smul_globalSections K X L.obj,b.map_smulₛₗ]
    have t' : p.appLE ⊤ ⊤ p.preimage_top.ge = p.appTop := p.appLE_eq_app
    exact congrArg (fun z : Γ(Y,⊤) => z • v i) (ConcreteCategory.congr_hom t' _)
  have l := same_values M y J v (fun i => read q (u i)) a
    (fun i => agrees p q d y t h (u i))
  refine l.trans ((congrArg (fun z : Γ(M.obj,⊤) => y ∈ M.obj.nonvanishingLocus z) e.symm).to_iff.trans ?_)
  exact (congrArg (fun U : Y.Opens => y ∈ U)
    (p.nonvanishingLocus_pullbackSectionsLE_top (M:=L.obj)
      (∑ i ∈ J, MvPolynomial.eval t (u i) • s i))).to_iff
end AffineParameters
end

section
/-! The absence of common zeros of varying sections persists in an affine neighbourhood -/
namespace AffineParameters
variable [X.Over (Spec (.of K))]
  (p : Y ⟶ X) (q : Y ⟶ space σ K) (L N : InvertibleSheaf X)


/-- Polynomial dependence in a vector space without choosing coordinates or assuming finiteness. -/
def polynomial {B : Type v} [AddCommGroup B] [Module K B] (s : (σ → K) → B) : Prop :=
  ∃ (n : ℕ) (b : Fin n → B) (u : Fin n → (MvPolynomial σ K)),
    ∀ t, s t = ∑ i, MvPolynomial.eval t (u i) • b i

theorem pathOpen (d : p ≫ (X ↘ Spec (.of K)) = q ≫ ground σ K)
    (s : (σ → K) → Γ(L.obj,⊤)) (u : polynomial s) :
    ∃ W : Y.Opens, ∀ t (y : Y), q y = point t →
      (y ∈ W ↔ p y ∈ L.obj.nonvanishingLocus (s t)) := by
  obtain ⟨n,b,v,g⟩ := u
  obtain ⟨W,w⟩ := sectionOpen p q L d Finset.univ b v
  exact ⟨W,fun t y h => by rw [g t]; exact w t y h⟩

theorem cover [IsProper (X ↘ Spec (.of K))]
    (s : (σ → K) → Γ(L.obj,⊤)) (r : (σ → K) → Γ(N.obj,⊤))
    (u : polynomial s) (v : polynomial r) {a : σ → K}
    (h : ∀ x : X, x ∈ L.obj.nonvanishingLocus (s a) ∨ x ∈ N.obj.nonvanishingLocus (r a)) :
    ∀ᶠ t : σ → K in around a, ∀ x : X,
      x ∈ L.obj.nonvanishingLocus (s t) ∨ x ∈ N.obj.nonvanishingLocus (r t) := by
  let f := X ↘ Spec (.of K)
  let p₀ := Limits.pullback.fst f (ground σ K)
  let q₀ := Limits.pullback.snd f (ground σ K)
  have c : p₀ ≫ f = q₀ ≫ ground σ K := Limits.pullback.condition
  obtain ⟨U,g⟩ := pathOpen p₀ q₀ L c s u
  obtain ⟨V,k⟩ := pathOpen p₀ q₀ N c r v
  exact spread f (fun t x => x ∈ L.obj.nonvanishingLocus (s t) ∨
    x ∈ N.obj.nonvanishingLocus (r t)) (U ⊔ V)
    (fun t y e => or_congr (g t y e) (k t y e)) h
end AffineParameters
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
