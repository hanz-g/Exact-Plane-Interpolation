import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.Modules.Biprod
import EPIPaperICommonNormalDirectionsCrossing094
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible

/-! I, 2.6. The logarithmic tangent sequence on the ambient scheme. -/

/-! Paper I, Proposition 2.6. Joint surjectivity on stalks implies an epimorphism of sheaves. -/
namespace EPI.Incidence.NormalDirections.Tangent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}}

open CategoryTheory.Limits
variable {P Q : X.Modules}

theorem morphism_ext (f g : P ⟶ Q) (h : ∀ x : X, f.stalkₗ x = g.stalkₗ x) :
    f = g := by
  apply Scheme.Modules.hom_ext
  intro U
  ext a
  refine TopCat.Presheaf.section_ext ⟨Q.presheaf,Q.isSheaf⟩ U (f.app U a) (g.app U a) ?_
  intro x hx
  exact (f.stalkₗ_germ U x hx a).symm.trans
    ((LinearMap.congr_fun (h x) _).trans (g.stalkₗ_germ U x hx a))

theorem epi_of_stalk (f : P ⟶ Q) (h : ∀ x : X, Function.Surjective (f.stalkₗ x)) :
    Epi f := by
  constructor
  intro Z a b e
  apply morphism_ext
  intro x
  ext v
  obtain ⟨w,rfl⟩ := h x v
  have he := congrArg (fun k : P ⟶ Z => k.stalkₗ x) e
  simp only [Hom.stalkₗ_comp] at he
  exact LinearMap.congr_fun he w

variable {J : Type*} [Fintype J] (F : J → X.Modules) [HasBiproduct F]

def stalk_linear (P Q : X.Modules) (x : X) :
    (P ⟶ Q) →+ (P.presheaf.stalk x →ₗ[X.presheaf.stalk x] Q.presheaf.stalk x) where
  toFun f := f.stalkₗ x
  map_zero' := Hom.stalkₗ_zero x
  map_add' f g := Hom.stalkₗ_add f g x

theorem biproduct_stalk_ext (x : X) (v w : (⨁ F).presheaf.stalk x)
    (h : ∀ j, (biproduct.π F j).stalkₗ x v = (biproduct.π F j).stalkₗ x w) :
    v = w := by
  have ht : (∑ j, biproduct.π F j ≫ biproduct.ι F j) = 𝟙 (⨁ F) := biproduct.total
  have he := congrArg (stalk_linear (⨁ F) (⨁ F) x) ht
  rw [map_sum] at he
  have k := (LinearMap.congr_fun he v).symm
  have l := (LinearMap.congr_fun he w).symm
  simp only [stalk_linear,AddMonoidHom.coe_mk,ZeroHom.coe_mk,LinearMap.sum_apply,
    Hom.stalkₗ_id,LinearMap.id_apply,Hom.stalkₗ_comp,LinearMap.comp_apply] at k l
  rw [k,l]
  exact Finset.sum_congr rfl fun j _ => congrArg ((biproduct.ι F j).stalkₗ x) (h j)

end
end EPI.Incidence.NormalDirections.Tangent

/-! Paper I, Proposition 2.6. The map to the sum of the normal sheaves is an epimorphism for SNC curves. -/
namespace EPI.Incidence.NormalDirections.Tangent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}}
open Opposite TopologicalSpace

open CategoryTheory.Limits

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
  {J : Type*} (C : J → X.IdealSheafData)

abbrev branches := fun j => normalImage (C j)

variable [HasBiproduct (branches C)]

/-- The second arrow in the logarithmic exact sequence. -/
def normalSum : tangent R X ⟶ ⨁ (branches C) :=
  biproduct.lift fun j => normalMap R (C j)

@[reassoc (attr := simp)]
theorem normalSum_component (j : J) :
    normalSum R C ≫ biproduct.π (branches C) j = normalMap R (C j) :=
  biproduct.lift_π _ j

variable [Fintype J] [(X.relativeDifferentials R).IsFinitePresentation]
  [∀ j, (conormal (C j)).IsFinitePresentation]
  [∀ j, (conormal (C j)).IsQuasicoherent]

theorem stalk_surjective (x : X) (hx : CrossingsAt R C x) :
    Function.Surjective ((normalSum R C).stalkₗ x) := by
  intro v
  obtain ⟨θ,hθ⟩ := prescribe_normal_germs R C x hx fun j =>
    (biproduct.π (branches C) j).stalkₗ x v
  refine ⟨θ, biproduct_stalk_ext (branches C) x _ _ fun j => ?_⟩
  change ((biproduct.π (branches C) j).stalkₗ x ∘ₗ (normalSum R C).stalkₗ x) θ = _
  rw [← Hom.stalkₗ_comp,normalSum_component]
  exact hθ j

theorem normalSum_epi (h : ∀ x : X, CrossingsAt R C x) : Epi (normalSum R C) :=
  epi_of_stalk _ fun x => stalk_surjective R C x (h x)

end
end EPI.Incidence.NormalDirections.Tangent

/-! Paper I, Proposition 2.6. Vanishing of the normal component is preservation of the actual stalk ideal. -/
namespace EPI.Incidence.NormalDirections.Tangent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}}
open Opposite TopologicalSpace

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
  (I : X.IdealSheafData) [(X.relativeDifferentials R).IsFinitePresentation]
  [(conormal I).IsFinitePresentation]

theorem zero_normalValue (y : I.subscheme)
    (s : I.sheaf.presheaf.stalk (I.subschemeι y)) :
    normalValue I y 0 s = 0 := by
  have h : directStalk I.subschemeι (normal I) y 0 = 0 :=
    map_zero ((normal I).presheaf.stalkPushforward AddCommGrpCat I.subschemeι.base y).hom
  rw [normalValue,h]
  exact LinearMap.congr_fun (map_zero (dualAt (conormal I) y)) (pullGerm I.subschemeι y I.sheaf s)

/-- A vector field preserves the ideal when it takes every local
equation back to the ideal. -/
def Preserves (x : X) (θ : (tangent R X).presheaf.stalk x) : Prop :=
  ∀ s : I.sheaf.presheaf.stalk x,
    dualAt (X.relativeDifferentials R) x θ (infinitesimal x R (equation I x s)) ∈ I.stalkIdeal x

theorem preserves_iff (y : I.subscheme)
    (θ : (tangent R X).presheaf.stalk (I.subschemeι y)) :
    Preserves R I (I.subschemeι y) θ ↔ ∀ s,
      normalValue I y ((normalMap R I).stalkₗ (I.subschemeι y) θ) s = 0 := by
  have hk : RingHom.ker (I.subschemeι.stalkMap y).hom = I.stalkIdeal (I.subschemeι y) := by
    rw [Scheme.Hom.ker_stalkMap_of_isClosedImmersion, I.ker_subschemeι]
  unfold Preserves
  refine forall_congr' fun s => ?_
  rw [normal_stalk,← hk]
  exact RingHom.mem_ker

theorem preserves_of_normal_zero {x : X} (hx : x ∈ Set.range I.subschemeι)
    (θ : (tangent R X).presheaf.stalk x)
    (h : (normalMap R I).stalkₗ x θ = 0) : Preserves R I x θ := by
  obtain ⟨y,rfl⟩ := hx
  rw [preserves_iff,h]
  exact zero_normalValue I y

theorem normal_zero_of_preserves [(conormal I).IsQuasicoherent] {x : X} (hx : x ∈ Set.range I.subschemeι)
    (hs : ∃ s, LocalGenerator I x s)
    (θ : (tangent R X).presheaf.stalk x)
    (h : Preserves R I x θ) : (normalMap R I).stalkₗ x θ = 0 := by
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨s,hg⟩ := hs
  apply LocalGenerator.normal_injective I y hg
  exact ((preserves_iff R I y θ).mp h s).trans (zero_normalValue I y s).symm

end
end EPI.Incidence.NormalDirections.Tangent

/-! Paper I, Proposition 2.6. Short exactness and identification with logarithmic tangent germs. -/
namespace EPI.Incidence.NormalDirections.Tangent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}}
open Opposite TopologicalSpace

open CategoryTheory.Limits

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
  {J : Type*} (C : J → X.IdealSheafData) [HasBiproduct (branches C)]

abbrev logTangent := kernel (normalSum R C)
abbrev logSequence := ShortComplex.kernelSequence (normalSum R C)

variable [Fintype J] [(X.relativeDifferentials R).IsFinitePresentation]
  [∀ j, (conormal (C j)).IsFinitePresentation]
  [∀ j, (conormal (C j)).IsQuasicoherent]

/-- The logarithmic tangent sequence for the family of curves. -/
theorem log_short_exact (h : ∀ x, CrossingsAt R C x) :
    (logSequence R C).ShortExact := by
  have := normalSum_epi R C h
  exact TauCeti.kernelSequence_shortExact _

/-- A vector field germ comes from the first sheaf precisely when
it preserves the ideal of every branch through the point. -/
theorem log_germs (x : X) (h : CrossingsAt R C x)
    (θ : (tangent R X).presheaf.stalk x) :
    (∃ t : (logTangent R C).presheaf.stalk x,
      (kernel.ι (normalSum R C)).stalkₗ x t = θ) ↔
      ∀ j, x ∈ Set.range (C j).subschemeι → Preserves R (C j) x θ := by
  have ex : Function.Exact ((kernel.ι (normalSum R C)).stalkₗ x)
      ((normalSum R C).stalkₗ x) :=
    exact_stalkₗ_of_exact (ShortComplex.kernelSequence_exact (normalSum R C)) x
  have comp (j : J) : (biproduct.π (branches C) j).stalkₗ x
      ((normalSum R C).stalkₗ x θ) = (normalMap R (C j)).stalkₗ x θ := by
    change ((biproduct.π (branches C) j).stalkₗ x ∘ₗ (normalSum R C).stalkₗ x) θ = _
    rw [← Hom.stalkₗ_comp,normalSum_component]
  constructor
  · intro e j hj
    refine preserves_of_normal_zero R (C j) hj θ ?_
    rw [← comp,(ex θ).mpr e,map_zero]
  · intro e
    apply (ex θ).mp
    refine biproduct_stalk_ext (branches C) x _ _ fun j => ?_
    rw [comp,map_zero]
    by_cases hj : x ∈ Set.range (C j).subschemeι
    · obtain ⟨_,_,_,hs⟩ := h
      obtain ⟨s,hg,_⟩ := hs ⟨j,hj⟩
      exact normal_zero_of_preserves R (C j) hj ⟨s,hg⟩ θ (e j hj)
    · exact (outside (C j).subschemeι (normal (C j)) x hj).elim _ _

end
end EPI.Incidence.NormalDirections.Tangent

/-! Paper I, Proposition 2.6. The logarithmic tangent sequence for actual effective Cartier curves. -/
namespace EPI.Incidence.NormalDirections.Tangent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}}
open Opposite TopologicalSpace

open CategoryTheory.Limits
variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
  {J : Type*} [Fintype J] (C : J → X.IdealSheafData)

theorem conormal_finite {I : X.IdealSheafData} (h : I.IsEffectiveCartier) :
    (conormal I).IsFinitePresentation := by
  let : I.sheaf.IsFinitePresentation :=
    inferInstanceAs h.toInvertibleSheaf.obj.IsFinitePresentation
  exact isFinitePresentation_pullback _ _

/-- The logarithmic sequence used in I, Proposition 2.6.  Smoothness
implies local finite presentation.  Neither projectivity nor negativity
nor an assumption on the number of marked points enters exactness. -/
theorem log_cartier [LocallyOfFinitePresentation (X ↘ Spec (.of R))]
    (d : ∀ j, (C j).IsEffectiveCartier) (h : ∀ x, CrossingsAt R C x) :
    (logSequence R C).ShortExact ∧
    ∀ (x : X) (θ : (tangent R X).presheaf.stalk x),
      (∃ t : (logTangent R C).presheaf.stalk x,
        (kernel.ι (normalSum R C)).stalkₗ x t = θ) ↔
      ∀ j, x ∈ Set.range (C j).subschemeι → Preserves R (C j) x θ := by
  let : ∀ j, (conormal (C j)).IsFinitePresentation := fun j => conormal_finite (d j)
  exact ⟨log_short_exact R C h, fun x => log_germs R C x (h x)⟩

end
end EPI.Incidence.NormalDirections.Tangent
