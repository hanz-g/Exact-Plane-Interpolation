import EPIPaperICommonSymmetricEvaluationKernel
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-! Upper semicontinuity of kernels of evaluation in a vector bundle on a curve, by regular scalar equations -/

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
open Module
attribute [local instance] Presented.split_qc Presented.pull_qc
open TauCeti.AlgebraicGeometry.Scheme.Modules
attribute [local instance] cohomologyBaseModule
open EPI.ActualNormalConnecting Branch

section
/-! On an affine chart the kernel of restriction to a closed subscheme is its ideal times the sections -/
variable (K)
variable {B N M : InvertibleSheaf X}
open LineExtension Scheme.IdealSheafData IsLocalRing EPI.NativeMatchedPoleFirstOrder
open EPI.Incidence.Coble.CurveEuler
variable {J : X.IdealSheafData}
open EPI.NativeCurveFinitePointAvoidance
variable (R : EPI.ExtRow B.obj N.obj)
variable {C : InvertibleSheaf X}
variable {H : InvertibleSheaf X}
variable {ι : Type*} [Fintype ι]
variable [T.IsQuasicoherent]

theorem affine_zero (J : X.IdealSheafData) (h : IsAffineOpen U) (s : Γ(T,U)) :
    J.subschemeι.pullbackSections T U s = 0 ↔
      s ∈ (J.ideal ⟨U,h⟩) • (⊤ : Submodule Γ(X,U) Γ(T,U)) := by
  let i := J.subschemeι
  let R := Γ(X,U)
  let S := Γ(J.subscheme,i ⁻¹ᵁ U)
  let : Algebra R S := (i.app U).hom.toAlgebra
  have u : Function.Surjective (algebraMap R S) := i.app_surjective U h
  have v : RingHom.ker (algebraMap R S) = J.ideal ⟨U,h⟩ := by
    rw [RingHom.algebraMap_toAlgebra,← i.ker_apply ⟨U,h⟩,J.ker_subschemeι]
  let q := TensorProduct.mk R S Γ(T,U) 1
  have k : LinearMap.ker q = J.ideal ⟨U,h⟩ • ⊤ :=
    (TensorProduct.ker_mk_one_of_surjective u).trans (congrArg (· • ⊤) v)
  rw [← k,LinearMap.mem_ker]
  let e := (i.pullbackSectionsEquiv T h (h.preimage i)).symm
  exact ((map_eq_zero_iff e e.injective).symm).trans
    (iff_of_eq (congrArg (· = 0) (i.pullbackSectionsEquiv_symm_pullbackSections T h (h.preimage i) s)))

omit [T.IsQuasicoherent] in
theorem full_zero {Y : Scheme.{u}} (g : Y ⟶ X) (a : ⊤ ≤ g ⁻¹ᵁ U) (s : Γ(T,⊤)) :
    g.pullbackSectionsLE T ⊤ ⊤ g.preimage_top.ge s = 0 ↔
      g.pullbackSections T U (T.presheaf.map U.leTop.op s) = 0 := by
  rw [← g.pullbackSectionsLE_map T ⊤ ⊤ g.preimage_top.ge U.leTop a s]
  have t (O : Y.Opens) (k : O = g ⁻¹ᵁ U) (x : Γ(T,U)) :
      g.pullbackSectionsLE T U O k.le x = 0 ↔ g.pullbackSections T U x = 0 := by
    subst O
    simp [Scheme.Hom.pullbackSectionsLE]
  exact t ⊤ (top_unique a).symm _
end

section
/-! Fibrewise vanishing in any affine basis is exactly the vanishing of every scalar coordinate -/
variable (K)
variable {B N M : InvertibleSheaf X}
open LineExtension Scheme.IdealSheafData IsLocalRing EPI.NativeMatchedPoleFirstOrder
open EPI.Incidence.Coble.CurveEuler
variable {J : X.IdealSheafData}
open EPI.NativeCurveFinitePointAvoidance
variable (R : EPI.ExtRow B.obj N.obj)
variable {C : InvertibleSheaf X}
variable {H : InvertibleSheaf X}
variable {ι : Type*} [Fintype ι]
variable [T.IsQuasicoherent]

theorem coordinates_ideal {R : Type*} [CommRing R] {D : Type*} [AddCommGroup D] [Module R D]
    (I : Ideal R) (e : D ≃ₗ[R] (ι → R)) (x : D) :
    x ∈ I • (⊤ : Submodule R D) ↔ ∀ i, e x i ∈ I := by
  classical
  constructor
  · intro h i
    let f := (LinearMap.proj i).comp e.toLinearMap
    have a : I • (⊤ : Submodule R D) ≤ Submodule.comap f I := by
      apply Submodule.smul_le.mpr
      intro r hr t _
      rw [Submodule.mem_comap,_root_.map_smul,smul_eq_mul]
      exact I.mul_mem_right _ hr
    exact a h
  · intro h
    let b := (Pi.basisFun R ι).map e.symm
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem_smul _ (Submodule.mem_top)
    simpa [b] using h i

theorem pointKernel_coordinates (J : X.IdealSheafData) (P : RationalSection K J)
    (a : Scheme.Modules.isFiniteLocallyFree X T) (S : Submodule K Γ(T,⊤))
    (h : IsAffineOpen U) (p : (J.support : Set X) ⊆ U)
    (e : Γ(T,U) ≃ₗ[Γ(X,U)] (ι → Γ(X,U))) (s : S) :
    s ∈ pointKernel K J S ↔
      ∀ i, P.residue p (e (T.presheaf.map U.leTop.op s.val) i) = 0 := by
  have f : ⊤ ≤ J.subschemeι ⁻¹ᵁ U := fun x _ => p (J.range_subschemeι.subset ⟨x,rfl⟩)
  rw [pointKernel_iff K J a,full_zero J.subschemeι f,affine_zero J h,
    coordinates_ideal _ e,P.kernel p h]
  rfl
end

section
/-! Kernel dimension for a varying scalar array admits a principal open upper bound -/
variable {B N M : InvertibleSheaf X}
open LineExtension Scheme.IdealSheafData IsLocalRing EPI.NativeMatchedPoleFirstOrder
open EPI.Incidence.Coble.CurveEuler
variable {J : X.IdealSheafData}
open EPI.NativeCurveFinitePointAvoidance
variable (R : EPI.ExtRow B.obj N.obj)
variable {C : InvertibleSheaf X}
variable {H : InvertibleSheaf X}
variable {ι : Type} {n : ℕ}
variable {E : Type u} [AddCommGroup E] [Module K E]
variable {F : Type u} [CommRing F] [Algebra K F]

def arrayMap (b : Basis (Fin n) K E) (t : ι × Fin n → K) : E →ₗ[K] (ι → K) :=
  LinearMap.pi (fun i => ∑ j, t (i,j) • b.coord j)

theorem arrayMap_apply (b : Basis (Fin n) K E) (t : ι × Fin n → K) (v : E) (i : ι) :
    arrayMap b t v i = ∑ j, t (i,j) * b.repr v j := by
  simp [arrayMap,LinearMap.sum_apply]

theorem array_upper [Module.Finite K E] (b : Basis (Fin n) K E) (u : ι × Fin n → K) :
    ∃ f : MvPolynomial (ι × Fin n) K, MvPolynomial.eval u f ≠ 0 ∧
      ∀ t, MvPolynomial.eval t f ≠ 0 →
        finrank K (LinearMap.ker (arrayMap b t)) ≤ finrank K (LinearMap.ker (arrayMap b u)) := by
  apply principal.mp
  apply decreasing u (fun t => LinearMap.ker (arrayMap b t))
  intro x hx
  have v : ¬ ∀ i, arrayMap b u x i = 0 := fun e => hx (LinearMap.mem_ker.mpr (funext e))
  obtain ⟨i,t⟩ := not_forall.mp v
  let f := fun y : ι × Fin n → K => (LinearMap.proj i).comp (arrayMap b y)
  refine ⟨f u,⟨f,rfl,?_,?_⟩,t⟩
  · intro z
    change scalar fun a => arrayMap b a z i
    simp only [arrayMap_apply]
    refine scalar.sum Finset.univ (fun j a => a (i,j) * b.repr z j) fun j => ?_
    exact scalar.mul (f:=fun a => a (i,j)) ⟨MvPolynomial.X (i,j),fun _ => MvPolynomial.eval_X _⟩
      (scalar.const _)
  · intro y z h
    exact congrFun (LinearMap.mem_ker.mp h) i
end

section
/-! A single element of the coefficient algebra controls the rank at every rational specialization -/
variable {B N M : InvertibleSheaf X}
open LineExtension Scheme.IdealSheafData IsLocalRing EPI.NativeMatchedPoleFirstOrder
open EPI.Incidence.Coble.CurveEuler
variable {J : X.IdealSheafData}
open EPI.NativeCurveFinitePointAvoidance
variable (R : EPI.ExtRow B.obj N.obj)
variable {C : InvertibleSheaf X}
variable {H : InvertibleSheaf X}
variable {ι : Type} {n : ℕ}
variable {E : Type u} [AddCommGroup E] [Module K E]
variable {F : Type u} [CommRing F] [Algebra K F]

def specialize (g : ι → E →ₗ[K] F) (v : F →ₐ[K] K) : E →ₗ[K] (ι → K) :=
  LinearMap.pi (fun i => v.toLinearMap.comp (g i))

theorem specialize_apply (g : ι → E →ₗ[K] F) (b : Basis (Fin n) K E) (v : F →ₐ[K] K) :
    specialize g v = arrayMap b (fun p => v (g p.1 (b p.2))) := by
  apply LinearMap.ext
  intro x
  funext i
  rw [arrayMap_apply]
  change v (g i x) = _
  conv_lhs => rw [← b.sum_repr x,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [_root_.map_smul,_root_.map_smul,smul_eq_mul,mul_comm]

theorem specialized_upper [Module.Finite K E] (g : ι → E →ₗ[K] F) (u : F →ₐ[K] K) :
    ∃ f : F, u f ≠ 0 ∧ ∀ v : F →ₐ[K] K, v f ≠ 0 →
      finrank K (LinearMap.ker (specialize g v)) ≤ finrank K (LinearMap.ker (specialize g u)) := by
  let b := finBasis K E
  let a : ι × Fin (finrank K E) → F := fun p => g p.1 (b p.2)
  obtain ⟨p,n,r⟩ := array_upper b (fun i => u (a i))
  have h (v : F →ₐ[K] K) : v (MvPolynomial.aeval a p) =
      MvPolynomial.eval (fun i => v (a i)) p := by
    rw [← AlgHom.comp_apply,MvPolynomial.comp_aeval,MvPolynomial.aeval_eq_eval]
  refine ⟨MvPolynomial.aeval a p,by rw [h];exact n,?_⟩
  intro v t
  rw [specialize_apply g b,specialize_apply g b]
  rw [h] at t
  exact r _ t
end

section
/-! The nonvanishing of a scalar at a rational section cuts out its principal open -/
variable (K)
variable {B N M : InvertibleSheaf X}
open LineExtension Scheme.IdealSheafData IsLocalRing EPI.NativeMatchedPoleFirstOrder
open EPI.Incidence.Coble.CurveEuler
variable {J : X.IdealSheafData}
open EPI.NativeCurveFinitePointAvoidance
variable (R : EPI.ExtRow B.obj N.obj)
variable {C : InvertibleSheaf X}
variable {H : InvertibleSheaf X}
variable {ι : Type} [Fintype ι]
variable [T.IsQuasicoherent]

theorem residue_basic (P : RationalSection K J) (p : (J.support : Set X) ⊆ U)
    (x : Γ(X,U)) : P.x (closedPoint K) ∈ X.basicOpen x ↔ P.residue p x ≠ 0 := by
  let e := Scheme.ΓSpecIso (.of K)
  have a := Scheme.basicOpen_appLE P.x ⊤ U (P.full p) x
  rw [top_inf_eq] at a
  let b := P.x.appLE U ⊤ (P.full p) x
  change closedPoint K ∈ P.x ⁻¹ᵁ X.basicOpen x ↔ e.hom b ≠ 0
  rw [← a]
  constructor
  · intro i h
    have z := (map_eq_zero_iff e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).injective).mp h
    change closedPoint K ∈ (Spec (.of K)).basicOpen b at i
    rw [z,Scheme.basicOpen_zero] at i
    exact i
  · intro n
    have t : IsUnit b := by
      have k := (isUnit_iff_ne_zero.mpr n).map e.inv.hom
      exact (congrArg IsUnit (ConcreteCategory.congr_hom e.hom_inv_id _)).mp k
    rw [Scheme.basicOpen_of_isUnit _ t]
    trivial
end

section
/-! One fixed array of regular functions presents all evaluation kernels on a trivializing chart -/
variable (K)
variable {B N M : InvertibleSheaf X}
open LineExtension Scheme.IdealSheafData IsLocalRing EPI.NativeMatchedPoleFirstOrder
open EPI.Incidence.Coble.CurveEuler
variable {J : X.IdealSheafData}
open EPI.NativeCurveFinitePointAvoidance
variable (R : EPI.ExtRow B.obj N.obj)
variable {C : InvertibleSheaf X}
variable {H : InvertibleSheaf X}
variable {ι : Type} [Fintype ι]
variable [T.IsQuasicoherent]

def sectionCoordinate (S : Submodule K Γ(T,⊤))
    (e : Γ(T,U) ≃ₗ[Γ(X,U)] (ι → Γ(X,U))) (i : ι) : S →ₗ[K] Γ(X,U) where
  toFun s := e (T.presheaf.map U.leTop.op s.val) i
  map_add' := by
    intro s t
    simp only [Submodule.coe_add,map_add,Pi.add_apply]
  map_smul' := by
    intro c s
    rw [Submodule.coe_smul,Scheme.Modules.base_smul_globalSections K X T,
      Scheme.Modules.map_smul,_root_.map_smul,Pi.smul_apply]
    rfl

theorem pointKernel_specialize (J : X.IdealSheafData) (P : RationalSection K J)
    (a : Scheme.Modules.isFiniteLocallyFree X T) (S : Submodule K Γ(T,⊤))
    (h : IsAffineOpen U) (p : (J.support : Set X) ⊆ U)
    (e : Γ(T,U) ≃ₗ[Γ(X,U)] (ι → Γ(X,U))) :
    pointKernel K J S =
      LinearMap.ker (specialize (sectionCoordinate K S e) (P.residue p)) := by
  ext x
  rw [pointKernel_coordinates K J P a S h p e,LinearMap.mem_ker]
  exact ⟨fun g => funext g,fun g => congrFun g⟩
end

section
/-! The evaluation kernel of any finite series is upper semicontinuous on the curve -/
variable (K)
variable {B N M : InvertibleSheaf X}
open LineExtension Scheme.IdealSheafData IsLocalRing EPI.NativeMatchedPoleFirstOrder
open EPI.Incidence.Coble.CurveEuler
variable {J : X.IdealSheafData}
open EPI.NativeCurveFinitePointAvoidance
variable (R : EPI.ExtRow B.obj N.obj)
variable {C : InvertibleSheaf X}
variable {H : InvertibleSheaf X}
variable {ι : Type} [Fintype ι]
variable [T.IsQuasicoherent]

theorem pointKernel_generic [IsIntegral X] [IsSeparated (X ↘ Spec (.of K))]
    (a : Scheme.Modules.isFiniteLocallyFree X T) (S : Submodule K Γ(T,⊤)) [Module.Finite K S]
    (h : IsAffineOpen U) (e : Γ(T,U) ≃ₗ[Γ(X,U)] (ι → Γ(X,U)))
    (p : Spec (.of K) ⟶ X) (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : p (closedPoint K) ∈ U) :
    onCurveOpen K fun r => finrank K (pointKernel K r.ker S) ≤ finrank K (pointKernel K p.ker S) := by
  let P : RationalSection K p.ker := ⟨p,hp,rfl⟩
  have t := P.contains u
  obtain ⟨f,n,g⟩ := specialized_upper (sectionCoordinate K S e) (P.residue t)
  have v := (residue_basic K P t f).mpr n
  have y : X.basicOpen f ≠ ⊥ := fun k => (show p (closedPoint K) ∈ (⊥ : X.Opens) from k ▸ v)
  refine ⟨X.basicOpen f,generic_mem y,?_⟩
  intro r hr i
  let R : RationalSection K r.ker := ⟨r,hr,rfl⟩
  have k := R.contains (show r (closedPoint K) ∈ U from X.basicOpen_le f i)
  rw [pointKernel_specialize K r.ker R a S h k e,pointKernel_specialize K p.ker P a S h t e]
  exact g (R.residue k) ((residue_basic K R k f).mp i)
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
