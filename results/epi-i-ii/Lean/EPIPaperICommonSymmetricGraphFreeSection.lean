import EPIPaperICommonSymmetricIndependentRanks

/-! Persistence of sections without zeros generating a fixed infinitesimal direction -/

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
open AffineParameters
variable {A : X.Modules} (D : EPI.ExtRow A T) (b : V ⟶ T)
open Lift (first)
variable {L : X.Modules} {K : Type u} [Field K] [X.Over (Spec (.of K))]
open Hartogs Filter
attribute [local instance] openAlgebra globalSectionsBaseModule
attribute [local instance 2100] Field.toCommRing
variable {σ : Type} (v : σ → (V ⟶ T)) (a : σ → K)
open TauCeti.AlgebraicGeometry
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable (I : X.IdealSheafData)
  [I.subscheme.Over (Spec (.of K))] [I.subschemeι.IsOver (Spec (.of K))]
open Module

section
/-! A nowhere-zero kernel vector persists for a polynomial family surjective at the centre -/
namespace Presented

variable {B C : Type u} [AddCommGroup B] [AddCommGroup C] [Module K B] [Module K C]

theorem deform_surjective [Module.Finite K C] [IsProper (X ↘ Spec (.of K))]
    (L N : InvertibleSheaf X) (f : (σ → K) → B →ₗ[K] C) (hf : family f)
    (l : B →ₗ[K] Γ(L.obj,⊤)) (r : B →ₗ[K] Γ(N.obj,⊤))
    (e : Function.Surjective (f a)) (x : B) (h : f a x = 0)
    (g : ∀ y : X, y ∈ L.obj.nonvanishingLocus (l x) ∨ y ∈ N.obj.nonvanishingLocus (r x)) :
    ∀ᶠ t in around a, ∃ z : B, f t z = 0 ∧ ∀ y : X,
        y ∈ L.obj.nonvanishingLocus (l z) ∨ y ∈ N.obj.nonvanishingLocus (r z) := by
  obtain ⟨j,p⟩ := (f a).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr e)
  obtain ⟨u,d,w,k,_⟩ := deform a f hf j (by rw [p]; exact Function.bijective_id) x h
  have s := AffineParameters.cover L N _ _ (d.map l) (d.map r) (a:=a) (by rw [w]; exact g)
  filter_upwards [s] with t b
  exact ⟨u t,k t,b⟩
end Presented
end

section
/-! The matching operator for an ordinary section in the distinguished direction -/
namespace Presented

variable (K)
def equations :
    (Γ(D.E,⊤) × Γ(V,⊤)) →ₗ[K] Γ(T,⊤) × jetTarget I V :=
  let l := LinearMap.fst K Γ(D.E,⊤) Γ(V,⊤)
  let r := LinearMap.snd K Γ(D.E,⊤) Γ(V,⊤)
  ((linear K D.p).comp l - (linear K b).comp r).prod
    ((restrictSections (K:=K) I.subschemeι V).comp r)

def variation :
    (Γ(D.E,⊤) × Γ(V,⊤)) →ₗ[K] Γ(T,⊤) × jetTarget I V :=
  (-(linear K b).comp (LinearMap.snd K Γ(D.E,⊤) Γ(V,⊤))).prod 0

theorem vary (c : V ⟶ T) (t : K) :
    equations D (slide c b t) K I = equations D b K I + t • variation D c K I := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · change D.p.app ⊤ x.1 - (slide c b t).app ⊤ x.2 =
      (D.p.app ⊤ x.1 - b.app ⊤ x.2) + t • (-(c.app ⊤ x.2))
    have e : (slide c b t).app ⊤ x.2 = b.app ⊤ x.2 + t • c.app ⊤ x.2 := by
      rw [slide,Hom.add_app,Hom.comp_app]
      change b.app ⊤ x.2 + (T.globalSectionsSmul (baseRingToGlobalSections K X t)).app ⊤
        (c.app ⊤ x.2) = _
      rw [globalSectionsSmul_app_top_apply,base_smul_globalSections K X _ t]
    rw [e,smul_neg,sub_add_eq_sub_sub,sub_eq_add_neg _ (t • _)]
  · change (equations D b K I x).2 = (equations D b K I x).2 + t • (0 : jetTarget I V)
    rw [smul_zero,add_zero]

theorem equations_family (N : Finset σ) :
    AffineParameters.family (fun t => equations D (translated b v a N t) K I) := by
  classical
  induction N using Finset.induction_on with
  | empty =>
    intro x l
    simp only [translated,Finset.sum_empty,add_zero]
    exact scalar.const _
  | @insert i N e ih =>
    intro x l
    simp only [translated_insert b v a i N e,vary D _ K I,LinearMap.add_apply,
      LinearMap.smul_apply,map_add,l.map_smul,smul_eq_mul]
    exact (ih x l).add (scalar.variable_shift i _ _)
end Presented
end

section
/-! The untwisted matching pair gives a global section generating the prescribed direction -/
namespace Presented

def direction (q : W ⟶ V) (I : X.IdealSheafData) : Prop :=
  ∃ s : Γ(W,⊤), projectedZero I q s ∧ zeroFree W s

variable (K)
variable [he : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X D.E]
  [hv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X V]

def freePair : Prop :=
  ∃ y : Γ(D.E,⊤) × Γ(V,⊤), equations D b K I y = 0 ∧
    ∀ x : X, x ∈ D.E.nonvanishingLocus y.1 ∨ x ∈ V.nonvanishingLocus y.2

theorem free_direction (h : freePair D b K I) : direction (D.along b).p I := by
  obtain ⟨y,e,n⟩ := h
  have k : D.p.app ⊤ y.1 - b.app ⊤ y.2 = 0 := congrArg Prod.fst e
  obtain ⟨s,i,j⟩ := Lift.components D b _ _ (sub_eq_zero.mp k)
  refine ⟨s,?_,?_⟩
  · unfold projectedZero
    rw [Scheme.Hom.pullbackSectionsLE_naturality,j]
    exact congrArg Prod.snd e
  intro x z
  rw [← (X.fromSpecResidueField x).pullbackSectionsLE_top] at z
  rcases n x with u|u
  · rw [← i] at u
    exact (mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ (Opens.mem_top x)).mp u
      (zero_under_map _ (first D b) s z)
  · rw [← j] at u
    exact (mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ (Opens.mem_top x)).mp u
      (zero_under_map _ (D.along b).p s z)
end Presented
end

section
/-! Generation of the marked direction persists near a regular matching pair -/
namespace Presented

variable [he : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X D.E]
  [hv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X V]
variable [IsProper (X ↘ Spec (.of K))]
  [Module.Finite K Γ(T,⊤)] [Module.Finite K (jetTarget I V)]

theorem free_near (N : Finset σ) (h : Function.Surjective (equations D b K I))
    (e : freePair D b K I) : ∀ᶠ t in around a,
      freePair D (translated b v a N t) K I := by
  obtain ⟨y,k,f⟩ := e
  exact deform_surjective (X:=X) a ⟨_,he⟩ ⟨_,hv⟩ _ (equations_family D b K v a I N)
    (LinearMap.fst K _ _) (LinearMap.snd K _ _) (by rw [translated_at]; exact h) y
    (by rw [translated_at]; exact k) f

theorem direction_near (N : Finset σ) (h : Function.Surjective (equations D b K I))
    (e : freePair D b K I) : ∀ᶠ t in around a,
      direction (D.along (translated b v a N t)).p I := by
  filter_upwards [free_near D b v a I N h e] with t x
  exact free_direction D _ K I x
end Presented
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
