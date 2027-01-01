import EPIPaperICommonSymmetricCanonicalWedge
import EPIPaperIScalarNonvanishingFrame
import EPINativeCurveFinitePointAvoidance

/-! One nonzero projection gives the second motion in every characteristic -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
open CategoryTheory.Limits
variable {M : InvertibleSheaf X} {i : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : i ≫ q = 0}

section
/-! One companion of determinant one suffices for exactness over any commutative ring -/
variable {R : Type u} [CommRing R] {H : ModuleCat.{u} R}
  (b : Module.Basis Bool R H)

theorem area_balance (x a v : H) :
    areaForm b v a • x = areaForm b x a • v + areaForm b v x • a := by
  apply b.repr.injective
  ext j
  simp only [map_add,_root_.map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,area_value]
  cases j <;> ring

theorem area_exact {a v : H} (p : areaForm b v a = 1) :
    Function.Injective (fun r : R => r • a) ∧
    Function.Surjective (fun x => areaForm b x a) ∧
    ∀ x, areaForm b x a = 0 → ∃ r : R, r • a = x := by
  refine ⟨?_,?_,?_⟩
  · intro r t m
    have n := congrArg (areaForm b v) m
    simpa [_root_.map_smul,p] using n
  · intro r
    refine ⟨r • v,?_⟩
    change areaForm b (r • v) a = r
    rw [_root_.map_smul,LinearMap.smul_apply,p,smul_eq_mul,mul_one]
  · intro x h
    have m := area_balance b x a v
    rw [p,h,one_smul,zero_smul,zero_add] at m
    exact ⟨_,m.symm⟩
end

section
/-! The alternating quotient is short exact wherever a single companion section generates the target -/
variable (d : (ShortComplex.mk _ _ z).ShortExact) (a : 𝟙_ X.Modules ⟶ V)

def hasCompanionAt (π : V ⟶ M.obj) (x : X) : Prop :=
  ∃ (O : X.Opens) (_ : x ∈ O) (e : LineFrame M.obj O) (v : Γ(V,O)), π.app O v = e.section₀

theorem companion_local (u : IsAffineOpen U) (e : LineFrame M.obj U) (v : Γ(V,U))
    (h : (wedgeInRow d a).app U v = e.section₀) :
    Function.Injective ((sectionsFunctor U).map a).hom ∧
    Function.Surjective ((sectionsFunctor U).map (wedgeInRow d a)).hom ∧
    ∀ x, (wedgeInRow d a).app U x = 0 → ∃ r, a.app U r = x := by
  obtain ⟨b,_,_,f⟩ := local_wedge d e u
  let y := a.app U (1 : Γ(X,U))
  have r : areaForm b v y = 1 := by
    refine (f a v).symm.trans ?_
    rw [h]
    exact e.synthesis.symm_apply_eq.mpr (one_smul _ _).symm
  obtain ⟨k,g,m⟩ := area_exact b r
  have eq (t : Γ(X,U)) : a.app U t = t • y := by
    have j := a.app_smul t (unitFrame U).section₀
    have w : t • (unitFrame U).section₀ = t := mul_one t
    rw [w] at j
    exact j
  refine ⟨?_,?_,?_⟩
  · intro s t l
    exact k ((eq s).symm.trans (l.trans (eq t)))
  · intro z
    obtain ⟨v,hv⟩ := g (e.synthesis.symm z)
    exact ⟨v,e.synthesis.symm.injective ((f a v).trans hv)⟩
  · intro x h
    obtain ⟨s,l⟩ := m x ((f a x).symm.trans
      ((congrArg e.synthesis.symm h).trans (map_zero _)))
    exact ⟨s,(eq s).trans l⟩

theorem wedge_from_companions (h : ∀ x, hasCompanionAt (wedgeInRow d a) x) :
    (ShortComplex.mk a (wedgeInRow d a) (wedge_self d a)).ShortExact := by
  let π := wedgeInRow d a
  let S := ShortComplex.mk a π (wedge_self d a)
  let B := {O : X.Opens // IsAffineOpen O ∧
    ∃ (e : LineFrame M.obj O) (v : Γ(V,O)), π.app O v = e.section₀}
  have u : Opens.IsBasis (Set.range (fun b : B => b.val)) := by
    refine Opens.isBasis_iff_nbhd.mpr fun {O x} hx => ?_
    obtain ⟨U,p,e,v,t⟩ := h x
    obtain ⟨W,n,y,g⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ U ⊓ O from ⟨p,hx⟩)
    let k : W ⟶ U := homOfLE (g.trans inf_le_left)
    refine ⟨W,⟨⟨W,n,e.restrict k,V.presheaf.map k.op v,?_⟩,rfl⟩,y,g.trans inf_le_right⟩
    exact (π.naturality_apply k v).trans (congrArg (M.obj.presheaf.map k.op) t)
  have g (c : B) := companion_local d a c.property.1 c.property.2.choose
    c.property.2.choose_spec.choose c.property.2.choose_spec.choose_spec
  have ha : Mono a := ⟨by
    intro Z f j l
    apply TauCeti.SheafOfModules.hom_ext_of_isBasis u
    intro c x
    exact (g c).1 (ConcreteCategory.congr_hom
      (congrArg (fun t : Z ⟶ V => t.app c.val) l) x)⟩
  have hπ : Epi π := Hom.epi_of_surjective_app_of_isBasis _ u (fun c => (g c).2.1)
  refine {mono_f := ha, epi_g := hπ, exact := ?_}
  apply S.exact_of_isBasis_sectionsFunctor u
  rintro _ ⟨c,rfl⟩
  exact (ShortComplex.moduleCat_exact_iff _).mpr (g c).2.2
end

section
/-! Translations by the given nowhere vanishing subline have constant projected section -/
variable (d : (ShortComplex.mk _ _ z).ShortExact) (a : 𝟙_ X.Modules ⟶ V)
open Filter
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
attribute [local instance] openAlgebra

def translateBy (i a : 𝟙_ X.Modules ⟶ V) (t : K) : 𝟙_ X.Modules ⟶ V :=
  a + i ≫ V.globalSectionsSmul (baseRingToGlobalSections K X t)

theorem translate_value (t : K) :
    (translateBy i a t).app U (1 : Γ(X,U)) =
      a.app U (1 : Γ(X,U)) + algebraMap K Γ(X,U) t • i.app U (1 : Γ(X,U)) := by
  rw [translateBy,Hom.add_app,Hom.comp_app,globalSectionsSmul_app]
  rfl

include z in
theorem translate_project (t : K) : translateBy i a t ≫ q = a ≫ q := by
  apply unit_equality
  intro O _ _
  have n : q.app O (i.app O (1 : Γ(X,O))) = 0 := by
    erw [← ConcreteCategory.comp_apply,← Hom.comp_app,z]
    rfl
  change q.app O ((translateBy i a t).app O (1 : Γ(X,O))) = _
  rw [translate_value,map_add,q.app_smul,n,smul_zero,add_zero]
  rfl

theorem translated_quotient (t : K) :
    i ≫ wedgeInRow d (translateBy i a t) = a ≫ q :=
  (wedge_include d _).trans (translate_project (z:=z) a t)

theorem nonzero_companion (t : K) {x : X}
    (h : x ∈ M.obj.nonvanishingLocus ((a ≫ q).app ⊤ (1 : Γ(X,⊤)))) :
    hasCompanionAt (wedgeInRow d (translateBy i a t)) x := by
  let O := M.obj.nonvanishingLocus ((a ≫ q).app ⊤ (1 : Γ(X,⊤)))
  let r := (𝟙_ X.Modules).presheaf.map O.leTop.op (1 : Γ(X,⊤))
  refine ⟨O,h,onGenerator _ le_rfl,i.app O r,?_⟩
  rw [← ConcreteCategory.comp_apply,← Hom.comp_app,translated_quotient]
  exact Hom.naturality_apply (a ≫ q) O.leTop (1 : Γ(X,⊤))
end

section
/-! A single simple coordinate excludes at most one parameter at each point -/
variable (d : (ShortComplex.mk _ _ z).ShortExact) (a : 𝟙_ X.Modules ⟶ V)
open Filter
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
attribute [local instance] openAlgebra

theorem companion_on_principal (π : V ⟶ M.obj) (e : LineFrame M.obj U)
    (v : Γ(V,U)) {x : X}
    (h : x ∈ X.basicOpen (e.synthesis.symm (π.app U v))) :
    hasCompanionAt π x := by
  let r := e.synthesis.symm (π.app U v)
  let W := X.basicOpen r
  let k : W ⟶ U := homOfLE (X.basicOpen_le r)
  have t : IsUnit (baseMap k r) := X.toRingedSpace.isUnit_res_basicOpen r
  obtain ⟨u,hu⟩ := t.exists_left_inv
  refine ⟨W,h,e.restrict k,u • V.presheaf.map k.op v,?_⟩
  have p : r • e.section₀ = π.app U v := e.synthesis.apply_symm_apply _
  rw [π.app_smul,π.naturality_apply,← p,Scheme.Modules.map_smul,← mul_smul]
  exact (congrArg (fun z : Γ(X,W) => z • (e.restrict k).section₀) hu).trans (one_smul _ _)

theorem principal_cofinite {x : X} (hx : x ∈ U) (f : K → Γ(X,U))
    (s : ∀ y t, f y - f t = algebraMap K Γ(X,U) (t-y)) :
    ∀ᶠ t in cofinite, x ∈ X.basicOpen (f t) := by
  apply Set.Subsingleton.finite
  intro a ha b hb
  change x ∉ X.basicOpen (f a) at ha
  change x ∉ X.basicOpen (f b) at hb
  by_contra hn
  have u : IsUnit (f a - f b) := (s a b).symm ▸
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hn))).map (algebraMap K Γ(X,U))
  let g := (X.presheaf.germ U x hx).hom
  have v := u.map g
  rw [map_sub,sub_eq_add_neg] at v
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add v with h|h
  · exact ha ((X.mem_basicOpen _ _ hx).mpr h)
  · exact hb ((X.mem_basicOpen _ _ hx).mpr (by simpa only [neg_neg] using h.neg))
end

section
/-! For the fixed inclusion and any vector of nonzero projection, the translated extensions exist for cofinitely many scalars -/
variable (d : (ShortComplex.mk _ _ z).ShortExact) (a : 𝟙_ X.Modules ⟶ V)
open Filter
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
attribute [local instance] openAlgebra

theorem translate_at_point (x : X) :
    ∀ᶠ t : K in cofinite, hasCompanionAt (wedgeInRow d (translateBy i a t)) x := by
  obtain ⟨U,u,hx,_,⟨e⟩⟩ := line_affine M (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨b,h,_,p⟩ := local_wedge d e u
  let f (t : K) := e.synthesis.symm ((wedgeInRow d (translateBy i a t)).app U (b true))
  let g := areaForm b (b true)
  have l : i.app U (1 : Γ(X,U)) = b false := h.includes
  have n : g (b false) = -1 := by
    unfold g
    erw [area_value,b.repr_self_apply true false,b.repr_self_apply true true,
      b.repr_self_apply false false,b.repr_self_apply false true]
    simp
  have r (t : K) : f t = g (a.app U (1 : Γ(X,U))) - algebraMap K Γ(X,U) t := by
    refine (p _ _).trans ?_
    change g _ = _
    erw [translate_value,l,map_add,_root_.map_smul,n,smul_eq_mul,mul_neg,mul_one]
    exact (sub_eq_add_neg _ _).symm
  have s (y t : K) : f y - f t = algebraMap K Γ(X,U) (t-y) := by
    rw [r,r,map_sub]
    abel
  filter_upwards [principal_cofinite hx f s] with t ht
  exact companion_on_principal _ e (b true) ht

theorem cofinite_translate [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    (n : (a ≫ q).app ⊤ (1 : Γ(X,⊤)) ≠ 0) :
    ∀ᶠ t : K in cofinite, (ShortComplex.mk _ _ (wedge_self d (translateBy i a t))).ShortExact := by
  classical
  have p := (EPI.NativeCurveFinitePointAvoidance.actual_native_line_nonzero_section_finite_zero_support
    K M _ n).1
  have f : ∀ᶠ t : K in cofinite, ∀ x ∈ p.toFinset,
      hasCompanionAt (wedgeInRow d (translateBy i a t)) x :=
    (eventually_all_finset p.toFinset).mpr (fun x _ => translate_at_point d a x)
  filter_upwards [f] with t ht
  apply wedge_from_companions
  intro x
  by_cases h : x ∈ M.obj.nonvanishingLocus ((a ≫ q).app ⊤ (1 : Γ(X,⊤)))
  · exact nonzero_companion d a t h
  · exact ht x (p.mem_toFinset.mpr h)
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
