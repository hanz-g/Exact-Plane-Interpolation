import EPIPaperICommonSymmetricGraphPresentation
import EPIPaperIActualNativeSaturatedFormalBinary

/-! Polynomial equations on a single space of sections detect failure of local lifts -/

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

section
/-! A polynomial lift through each prescribed affine coefficient -/
namespace Presented

theorem compatible.slide_by {c : V ⟶ T} {w : LineFrame D.E U} {q : LineFrame V U}
    {x y : Γ(X,U)} (h : compatible D b w q x) (e : compatible D c w q y)
    (k : K) : compatible D (slide c b k) w q (x+k • y) := by
  unfold compatible at *
  rw [slide_app,Algebra.smul_def,add_smul,mul_smul,map_add,h,D.p.app_smul,e]

theorem lifts [A.IsQuasicoherent] [T.IsQuasicoherent]
    (N : Finset σ) (C : Patch D V L U) {z : Γ(X,U)}
    (e : compatible D b C.pole C.quotient z) :
    ∃ Z : (σ → K) → Γ(X,U), polynomial Z ∧ Z a = z ∧
      ∀ t, compatible D (translated b v a N t) C.pole C.quotient (Z t) := by
  classical
  induction N using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => z,polynomial.constant z,rfl,fun t => by
      simpa only [translated,Finset.sum_empty,add_zero] using e⟩
  | @insert i N hi ih =>
    obtain ⟨Z,p,u,f⟩ := ih
    obtain ⟨x,h⟩ := coefficient D (v i) C.aff C.pole C.quotient
    have s : scalar fun t : σ → K => t i - a i := by
      simpa only [mul_one] using scalar.variable_shift i (a i) (1 : K)
    refine ⟨fun t => Z t + (t i - a i) • x,p.add (polynomial.smul s (polynomial.constant x)),
      by simp [u],fun t => ?_⟩
    rw [translated_insert b v a i N hi]
    exact compatible.slide_by D _ (f t) h _
end Presented
end

section
/-! Base-field linear coordinates and fixed ambient image for weighted sections -/
namespace Presented

variable (K)
def coordinates [W.IsQuasicoherent] (h : IsAffineOpen U) (c : Pair W U)
    (l : LineFrame L U) (m : ℕ) :
    Γ(symPow W m ⊗ L,⊤) →ₗ[K] (Fin (m+1) → Γ(X,U)) where
  toFun := coords h c l
  map_add' s t := by simp only [coords,map_add]
  map_smul' r s := by
    change coords h c l (baseRingToGlobalSections K X r • s) = r • coords h c l s
    rw [coords_smul]
    rfl

theorem split_qc [W.IsQuasicoherent] [V.IsQuasicoherent] : (W ⊞ V).IsQuasicoherent :=
  (Scheme.Modules.isQuasicoherent X).prop_X₂_of_shortExact
    (ambient W V).short inferInstance inferInstance

theorem pull_qc [A.IsQuasicoherent] [V.IsQuasicoherent] : (D.along b).E.IsQuasicoherent :=
  (Scheme.Modules.isQuasicoherent X).prop_X₂_of_shortExact
    (D.along b).short inferInstance inferInstance

attribute [local instance] split_qc pull_qc

variable [A.IsQuasicoherent] [V.IsQuasicoherent] [D.E.IsQuasicoherent]

def image (I : X.IdealSheafData) (u : ℕ → ℕ) (m : ℕ) (L : X.Modules) :
    Submodule K Γ(symPow (D.E ⊞ V) m ⊗ L,⊤) :=
  (actualSaturatedWeightedSections (K:=K) (D.along b).i (D.along b).p I u m L).map
    (linear K (project (embed D b) m L))
end Presented
end

section
/-! Every ambient image satisfies all the shifted divisibility conditions -/
namespace Presented

attribute [local instance] split_qc pull_qc
variable [A.IsQuasicoherent] [V.IsQuasicoherent] [D.E.IsQuasicoherent]
variable (I : X.IdealSheafData) (u : ℕ → ℕ)

def satisfies (s : Γ(symPow (D.E ⊞ V) m ⊗ L,⊤)) : Prop :=
  ∀ (U : X.Opens) (C : Patch D V L U) (z : Γ(X,U)),
    compatible D b C.pole C.quotient z →
      shear (-z) m (coords C.aff C.base C.twist s) ∈
        (flag (I.ideal ⟨U,C.aff⟩) u m).map (dilation C.r m)

theorem necessary (s : Γ(symPow (D.E ⊞ V) m ⊗ L,⊤))
    (h : s ∈ image D b K I u m L) : satisfies D b I u s := by
  obtain ⟨x,hx,rfl⟩ := h
  intro U C z e
  obtain ⟨d,k,t⟩ := triangle D b C e
  apply (t.test C.aff C.twist I u _).mpr
  refine ⟨(symPow (D.along b).E m ⊗ L).presheaf.map U.leTop.op x,?_,?_⟩
  · exact (project (embed D b) m L).naturality_apply U.leTop x
  exact (mem_weighted.mp hx) _ C.aff C.kernel d k C.twist
end Presented
end

section
/-! A failed local lift yields a polynomial scalar equation on the fixed ambient space -/
namespace Presented

attribute [local instance] split_qc pull_qc
variable [A.IsQuasicoherent] [V.IsQuasicoherent] [D.E.IsQuasicoherent]
variable (I : X.IdealSheafData) (u : ℕ → ℕ)

theorem separate [T.IsQuasicoherent] (N : Finset σ)
    (s : Γ(symPow (D.E ⊞ V) m ⊗ L,⊤)) (h : ¬ satisfies D b I u s) :
    ∃ l ∈ AffineParameters.tests a (fun t x => x ∈ image D (translated b v a N t) K I u m L), l s ≠ 0 := by
  unfold satisfies at h
  push Not at h
  obtain ⟨U,C,z,e,h⟩ := h
  obtain ⟨Z,p,k,y⟩ := lifts D b v a N C e
  let F := fun t x => x ∈ image D (translated b v a N t) K I u m L
  let B := (flag (I.ideal ⟨U,C.aff⟩) u m).map (dilation C.r m)
  refine scalar_test a F _ (B.restrictScalars K)
    (shift_family p.neg (coordinates K C.aff C.base C.twist m)) ?_ s ?_
  · intro t x hx
    exact necessary D _ I u x hx U C (Z t) (y t)
  · change shear (-(Z a)) m (coords C.aff C.base C.twist s) ∉ B
    rw [k]
    exact h
end Presented
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
