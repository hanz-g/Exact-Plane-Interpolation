import EPIPaperICommonSymmetricAffineKernel
import EPIPaperICommonSymmetricExtensionSpace

/-! I, Lemma 6.2. One block on sections vanishing to order two at Q controls the four tests. A single nowhere-zero member persists on the same open. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open Module Filter

section
/-! A single square block controls the four conclusions of Lemma 6.2. -/
variable {K : Type u} [Field K]
  {A B C U D : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup U] [AddCommGroup D] [Module K A] [Module K B] [Module K C]
  [Module K U] [Module K D] {σ : Type}
open AffineParameters
namespace IndependentJet

/-- The two evaluation tests are controlled by just one square block,
the jets of the sections that vanish to order two at the moving point.
Here A and U model sections of V(-Q) and V, respectively. -/
theorem four_ranks [Module.Finite K A] [Module.Finite K U]
    [Module.Finite K C] [Module.Finite K B]
    (i : A →ₗ[K] U) (j : A →ₗ[K] B) (q : U →ₗ[K] D) (L : U →ₗ[K] C)
    (a : finrank K A = 5) (b : finrank K B = 2)
    (c : finrank K C = 3) (u : finrank K U = 7)
    (z : ∀ x, q (i x) = 0) (s : Function.Surjective q)
    (r : ∀ x, L (i x) = 0 → j x = 0 → x = 0) :
    finrank K (LinearMap.ker L) = 4 ∧
    finrank K (LinearMap.ker (L.comp i)) = 2 ∧
    Function.Surjective (q.comp (LinearMap.ker L).subtype) ∧
    Function.Bijective (j.comp (LinearMap.ker (L.comp i)).subtype) := by
  have t : Function.Surjective (L.comp i) := by
    intro y
    obtain ⟨x,h⟩ := (iso_on_kernel (L.comp i) j (by omega) r).2 y
    exact ⟨x.val,h⟩
  have v : Function.Surjective L := by
    intro y
    obtain ⟨x,h⟩ := t y
    exact ⟨i x,h⟩
  have m := L.finrank_range_add_finrank_ker
  have n := (L.comp i).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr v,finrank_top] at m
  rw [LinearMap.range_eq_top.mpr t,finrank_top] at n
  refine ⟨by omega,by omega,?_,iso_on_kernel j (L.comp i) (by omega) (fun x h g => r x g h)⟩
  intro y
  obtain ⟨w,hw⟩ := s y
  obtain ⟨x,hx⟩ := t (L w)
  change L (i x) = L w at hx
  refine ⟨⟨w - i x,LinearMap.mem_ker.mpr (by rw [map_sub,hx,sub_self])⟩,?_⟩
  change q (w - i x) = y
  rw [map_sub,z,sub_zero,hw]

/-- Surjectivity on a subspace always implies surjectivity on the ambient space. -/
theorem ambient (q : U →ₗ[K] D) (V : Submodule K U)
    (h : Function.Surjective (fun x : V => q x.val)) : Function.Surjective q := by
  intro y
  obtain ⟨x,g⟩ := h y
  exact ⟨x.val,g⟩

end IndependentJet
end

section
/-! A common open for all four ranks and a good member. -/
variable {K : Type u} [Field K]
  {A B C U D : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup U] [AddCommGroup D] [Module K A] [Module K B] [Module K C]
  [Module K U] [Module K D] {σ : Type}
open AffineParameters
namespace IndependentJet

/-- The open part of the argument does not use a choice of frames. A
polynomial deformation of the projection works whenever the good-section
test is open on polynomial paths in the fixed space of sections. -/
theorem simultaneous [Module.Finite K A] [Module.Finite K U]
    [Module.Finite K C] [Module.Finite K B]
    (i : A →ₗ[K] U) (j : A →ₗ[K] B) (q : U →ₗ[K] D)
    (L : (σ → K) → U →ₗ[K] C) (hL : family L) (p : σ → K)
    (a : finrank K A = 5) (b : finrank K B = 2)
    (c : finrank K C = 3) (u : finrank K U = 7)
    (z : ∀ x, q (i x) = 0) (s : Function.Surjective q)
    (r : Function.Injective (j.comp (LinearMap.ker ((L p).comp i)).subtype))
    (H : A → Prop) (v : A) (h : L p (i v) = 0)
    (g : ∀ w : (σ → K) → A, polynomial w → w p = v → ∀ᶠ t in around p, H (w t)) :
    ∀ᶠ t in around p,
      finrank K (LinearMap.ker (L t)) = 4 ∧
      finrank K (LinearMap.ker ((L t).comp i)) = 2 ∧
      Function.Surjective (q.comp (LinearMap.ker (L t)).subtype) ∧
      Function.Bijective (j.comp (LinearMap.ker ((L t).comp i)).subtype) ∧
      ∃ x : LinearMap.ker ((L t).comp i), H x.val := by
  let F := fun t => (L t).comp i
  have d : ∀ x : A, F p x = 0 → j x = 0 → x = 0 := by
    intro x hx jx
    let m : LinearMap.ker ((L p).comp i) := ⟨x,hx⟩
    exact congrArg Subtype.val ((injective_iff_map_eq_zero _).mp r m jx)
  obtain ⟨w,f,e,k,l⟩ := deform p F (fun x => hL (i x)) (LinearMap.ker j).subtype
    (iso_on_kernel (F p) j (by omega) d) v h
  filter_upwards [l,g w f e] with t ht hg
  have nondeg : ∀ x, L t (i x) = 0 → j x = 0 → x = 0 := by
    intro x hx jx
    let m : LinearMap.ker j := ⟨x,jx⟩
    exact congrArg Subtype.val ((injective_iff_map_eq_zero _).mp ht m hx)
  obtain ⟨m,n,f₀,f₁⟩ := four_ranks i j q (L t) a b c u z s nondeg
  exact ⟨m,n,f₀,f₁,⟨w t,k t⟩,hg⟩
end IndependentJet
end

section
/-! Openness along polynomial paths in sections of a fixed bundle. -/
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)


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
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] globalSectionsBaseModule
variable {B : Type u} [AddCommGroup B] [Module K B]
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)
open TauCeti.AlgebraicGeometry.Scheme.Modules
variable {σ : Type}
open AffineParameters
namespace IndependentJet

/-- Two line-valued observations with disjoint zero loci suffice to
certify zero-freeness. The observations need not split the bundle. -/
def Seen (s : Γ(V,⊤)) : Prop :=
  ∃ (L N : InvertibleSheaf X) (l : V ⟶ L.obj) (r : V ⟶ N.obj),
    ∀ x : X, let f := X.fromSpecResidueField x
      f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge (l.app ⊤ s) ≠ 0 ∨
      f.pullbackSectionsLE N.obj ⊤ ⊤ f.preimage_top.ge (r.app ⊤ s) ≠ 0

theorem Seen.near [IsProper (X ↘ Spec (.of K))]
    {s : Γ(V,⊤)} (h : Seen (V:=V) s)
    (a : σ → K) (w : (σ → K) → Γ(V,⊤)) (m : polynomial w) (e : w a = s) :
    ∀ᶠ t in around a, zeroFree V (w t) := by
  obtain ⟨L,N,l,r,g⟩ := h
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L.obj := L.property
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N.obj := N.property
  have p : ∀ x : X, x ∈ L.obj.nonvanishingLocus (linear K l (w a)) ∨
      x ∈ N.obj.nonvanishingLocus (linear K r (w a)) := by
    intro x
    rw [e,mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ (Opens.mem_top x),
      mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ (Opens.mem_top x)]
    exact g x
  filter_upwards [AffineParameters.cover L N _ _ (m.map (linear K l)) (m.map (linear K r)) (a:=a) p]
    with t ht
  intro x hx
  let f := X.fromSpecResidueField x
  rw [← f.pullbackSectionsLE_top] at hx
  rcases ht x with v|v
  · exact (mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ (Opens.mem_top x)).mp v
      (zero_under_map f l _ hx)
  · exact (mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ (Opens.mem_top x)).mp v
      (zero_under_map f r _ hx)
end IndependentJet
end

section
/-! Detect the initial good member by two line-valued observations. -/
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)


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
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] globalSectionsBaseModule
variable {B : Type u} [AddCommGroup B] [Module K B]
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)
open TauCeti.AlgebraicGeometry.Scheme.Modules
variable {σ : Type}
open AffineParameters
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
namespace IndependentJet

/-- Choose the pole away from the zero divisor of the projected section.
This gives two fixed observations, valid also for sections which no
longer satisfy the original projected-jet condition. -/
theorem seen_of_member [IsAlgClosed K]
    (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (x : kernelAt K I o.ker R.p) (z : zeroFree (R.E ⊗ o.ker.sheaf) x.val) :
    Seen (V:=R.E ⊗ o.ker.sheaf) x.val := by
  obtain ⟨r,hr,_,y⟩ := choose_support (M:=M) R I o h x z
  obtain ⟨H,t⟩ := high_pole (M:=M) r hr u d
  obtain ⟨b,⟨e,_,k⟩⟩ := presentation_of_row (M:=M) R (poleRow H) t
  have P := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (s:=o) (f:=X ↘ Spec (.of K)) (hs:=h)).isEffectiveCartier
  let D := poleRow H
  let l := (e.hom ▷ o.ker.sheaf) ≫ (first D b ▷ o.ker.sheaf)
  let s := Scheme.Modules.Hom.app (e.hom ▷ o.ker.sheaf) ⊤ x.val
  have w : (readPair D b o.ker s).2 = Scheme.Modules.Hom.app (R.p ▷ o.ker.sheaf) ⊤ x.val :=
    map_twisted_app _ _ _ k _
  refine ⟨lineOnTwist (withPole H) P,lineOnTwist M P,l,R.p ▷ o.ker.sheaf,?_⟩
  intro a
  by_cases f : a = r (closedPoint K)
  · subst a
    exact Or.inr y
  let g := X.fromSpecResidueField a
  have v : IsIso ((Scheme.Modules.pullback g).map D.i) :=
    detect_away _ r hr H fun i => by rwa [X.fromSpecResidueField_apply]
  apply or_iff_not_imp_left.mpr
  intro n m
  have j := pair_fibre_zero P g D b v s (not_ne_iff.mp n) (by rw [w];exact m)
  have hj := zero_under_map g (e.inv ▷ o.ker.sheaf) s j
  unfold s at hj
  apply z a
  rw [← g.pullbackSectionsLE_top]
  exact (congrArg (g.pullbackSectionsLE (R.E ⊗ o.ker.sheaf) ⊤ ⊤ g.preimage_top.ge)
    (cancel_twisted_app (J:=o.ker) e x.val).symm).trans hj
end IndependentJet
end

section
/-! The two evaluations and the generic member on a fixed bundle. -/
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)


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
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] globalSectionsBaseModule
variable {B : Type u} [AddCommGroup B] [Module K B]
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)
open TauCeti.AlgebraicGeometry.Scheme.Modules
variable {σ : Type}
open AffineParameters
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
namespace IndependentJet
open EPI.NativeFirstIdealResidueWedge

/-- Restriction of a projected condition to the actual twist by minus Q. -/
abbrev twist (J : X.IdealSheafData) (B₀ : Submodule K Γ(V,⊤)) :
    Submodule K Γ(V ⊗ J.sheaf,⊤) :=
  B₀.comap (linear K (includeIdeal V J))

/-- Both evaluations use the original marked scheme. The final condition
is independent of any basis of the pencil. -/
structure Tests (J : X.IdealSheafData) (B₀ : Submodule K Γ(V,⊤)) : Prop where
  four : finrank K B₀ = 4
  two : finrank K (twist (V:=V) J B₀) = 2
  value : Function.Surjective (fun x : B₀ =>
    J.subschemeι.pullbackSectionsLE V ⊤ ⊤ J.subschemeι.preimage_top.ge x.val)
  derivative : Function.Bijective (fun s : twist (V:=V) J B₀ =>
    J.subschemeι.pullbackSectionsLE (V ⊗ J.sheaf) ⊤ ⊤ J.subschemeι.preimage_top.ge s.val)
  member : ∃ s : twist (V:=V) J B₀, zeroFree (V ⊗ J.sheaf) s.val
  general : ∀ e : Basis (Fin 2) K (twist (V:=V) J B₀), ∀ᶠ c : K in cofinite,
    zeroFree (V ⊗ J.sheaf) ((e 0).val + c • (e 1).val)

/-- A good section and injectivity at Q suffice for any pencil,
regardless of the direction used to impose the jets. -/
theorem generic_of_good (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _) (hJ : J = o.ker^1)
    (S : Submodule K Γ(R.E ⊗ J.sheaf,⊤))
    (i : Function.Injective (fun x : S => J.subschemeι.pullbackSectionsLE (R.E ⊗ J.sheaf)
      ⊤ ⊤ J.subschemeι.preimage_top.ge x.val))
    (m : ∃ s : S, zeroFree (R.E ⊗ J.sheaf) s.val) :
    ∀ e : Basis (Fin 2) K S, ∀ᶠ c : K in cofinite,
      zeroFree (R.E ⊗ J.sheaf) ((e 0).val + c • (e 1).val) := by
  subst J
  intro e
  let J := o.ker^1
  let _ : J.subscheme.Over (Spec (.of K)) := ⟨J.subschemeι ≫ (X ↘ Spec (.of K))⟩
  let _ : J.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  let W := R.E ⊗ J.sheaf
  let b := (restrictSections (K:=K) J.subschemeι W).comp S.subtype
  have u : Function.Injective b := i
  have l := e.linearIndependent.map' b (LinearMap.ker_eq_bot.mpr u)
  obtain ⟨⟨V,w⟩,z⟩ := actual_native_first_ideal_residue_wedge K M R o h (fun i => (e i).val) l
  exact basis_moves W V w _ e m (o (closedPoint K)) z
end IndependentJet
end

section
/-! Paper I, Lemma 6.2 in arbitrary polynomial families on a fixed extension. -/
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)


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
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] globalSectionsBaseModule
variable {B : Type u} [AddCommGroup B] [Module K B]
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)
open TauCeti.AlgebraicGeometry.Scheme.Modules
variable {σ : Type}
open AffineParameters
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
variable {C : Type u} [AddCommGroup C] [Module K C]
namespace IndependentJet

local instance rowSections : Module K Γ(R.E,⊤) :=
  globalSectionsBaseModule K X R.E

/-- The rank and pencil tests hold on one neighbourhood for every
polynomial family of linear observations with the right central kernel.
In particular only the central direction is required to come from R. -/
theorem near [IsAlgClosed K] (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (m : MovingRow K M I o R)
    (c : finrank K C = 3) (L : (σ → K) → Γ(R.E,⊤) →ₗ[K] C)
    (hL : family L) (p : σ → K) (k : LinearMap.ker (L p) = markedKernel K I R.p) :
    ∀ᶠ t in around p, Tests (V:=R.E) o.ker (LinearMap.ker (L t)) := by
  let J := o.ker
  let _ : J.subscheme.Over (Spec (.of K)) := ⟨J.subschemeι ≫ (X ↘ Spec (.of K))⟩
  let _ : J.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  let i := linear K (includeIdeal R.E J)
  let q := restrictSections (K:=K) J.subschemeι R.E
  let j := restrictSections (K:=K) J.subschemeι (R.E ⊗ J.sheaf)
  have a : finrank K Γ(R.E ⊗ J.sheaf,⊤) = 5 := m.five
  have b : finrank K Γ(R.E,⊤) = 7 := m.seven
  have g : Function.Bijective (j.comp (kernelAt K I J R.p).subtype) := m.ranks.2.2.2
  have f : finrank K (jetTarget J (R.E ⊗ J.sheaf)) = 2 :=
    (LinearEquiv.ofBijective _ g).finrank_eq.symm.trans m.ranks.2.1
  let _ : FiniteDimensional K Γ(R.E ⊗ J.sheaf,⊤) := .of_finrank_eq_succ a
  let _ : FiniteDimensional K Γ(R.E,⊤) := .of_finrank_eq_succ b
  let _ : FiniteDimensional K C := .of_finrank_eq_succ c
  let _ : FiniteDimensional K (jetTarget J (R.E ⊗ J.sheaf)) := .of_finrank_eq_succ f
  have z (x : Γ(R.E ⊗ J.sheaf,⊤)) : q (i x) = 0 := by
    have r : Scheme.Modules.isFiniteLocallyFree X R.E :=
      (Scheme.Modules.isFiniteLocallyFree X).prop_X₂_of_shortExact R.short
        (Scheme.Modules.isFiniteLocallyFree X).prop_unit
        ((InvertibleSheaf.toFiniteLocallyFree X).obj M).property
    let F : FiniteLocallyFreeSheaf X := ⟨R.E,r⟩
    apply (actual_native_closed_bundle_section_kernel J F (i x)).mpr
    exact ⟨x,rfl,fun _ y => idealApp_injective J F y⟩
  have s : Function.Surjective q := ambient q (markedKernel K I R.p) m.ranks.2.2.1
  have w : LinearMap.ker ((L p).comp i) = kernelAt K I J R.p :=
    congrArg (fun Z => Submodule.comap i Z) k
  have r : Function.Injective (j.comp (LinearMap.ker ((L p).comp i)).subtype) := by
    rw [w]
    exact g.1
  obtain ⟨x,hx⟩ := m.nonempty
  have e : L p (i x.val) = 0 :=
    LinearMap.mem_ker.mp (show x.val ∈ LinearMap.ker ((L p).comp i) by rw [w];exact x.property)
  have l := seen_of_member (M:=M) R I o h u d x hx
  filter_upwards [simultaneous i j q L hL p a f c b z s r (zeroFree (R.E ⊗ J.sheaf))
    x.val e (l.near p)] with t ht
  obtain ⟨four,two,ev,der,good⟩ := ht
  exact ⟨four,two,ev,der,good,
    generic_of_good (M:=M) R o h (J:=J) (pow_one _).symm _ der.1 good⟩
end IndependentJet
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
