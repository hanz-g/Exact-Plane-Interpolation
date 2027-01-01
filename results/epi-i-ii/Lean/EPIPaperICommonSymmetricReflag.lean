import EPIPaperICommonSymmetricPolarPair

/-! Transfer from a negative subline using an ordinary centre with agreeing direction -/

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
variable (K)
variable {B N M : InvertibleSheaf X}
open LineExtension Scheme.IdealSheafData IsLocalRing EPI.NativeMatchedPoleFirstOrder
open EPI.Incidence.Coble.CurveEuler
variable {J : X.IdealSheafData}

section
/-! Weighted dimension is invariant under an arbitrary comparison fixing the ends -/
namespace Presented

variable [A.IsQuasicoherent] [V.IsQuasicoherent]
  (R S : EPI.ExtRow A V) [R.E.IsQuasicoherent] [S.E.IsQuasicoherent]

theorem count_same (h : R.Same S) (w : ℕ → ℕ) (m : ℕ) (L : X.Modules) :
    count K R I w m L = count K S I w m L := by
  obtain ⟨g,i,p⟩ := h
  have j : g.inv ≫ R.p = S.p := by rw [← p,Iso.inv_hom_id_assoc]
  have t : S.i ≫ g.inv = R.i := by rw [← i,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  let E := (symTwist X m L).mapIso g
  let l : actualSaturatedWeightedSections (K:=K) R.i R.p I w m L →ₗ[K]
      actualSaturatedWeightedSections (K:=K) S.i S.p I w m L :=
    (linear K (project g.hom m L)).restrict (fun _ a => match_weighted R.short g i j a)
  have b : Function.Bijective l := by
    constructor
    · intro x y r
      exact Subtype.ext ((ConcreteCategory.bijective_of_isIso (E.hom.app ⊤)).injective
        (congrArg Subtype.val r))
    · intro y
      refine ⟨⟨(project g.inv m L).app ⊤ y.val,match_weighted S.short g.symm t p y.property⟩,
        Subtype.ext ?_⟩
      exact congrArg (fun f : (symTwist X m L).obj S.E ⟶ (symTwist X m L).obj S.E =>
        f.app ⊤ y.val) E.inv_hom_id
  exact (LinearEquiv.ofBijective l b).finrank_eq
end Presented
end

section
/-! Moving from a negative-line example to a trivial-line extension without any presentation as input -/
namespace Presented

variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (R : EPI.ExtRow B.obj N.obj)

theorem from_centre [IsAlgClosed K] [Infinite K] (p : Spec (.of K) ⟶ X)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _) (g : HasGenus (X ↘ Spec (.of K)) 2)
    (e : B.obj ⊗ N.obj ≅ M.obj) (d : M.eulerDegree K = 9) (t : B.eulerDegree K < 0)
    (r : finrank K (markedKernel K (p.ker^3) R.p) = 4)
    (z : direction R.p (p.ker^3)) (l : ∀ A : EPI.ExtRow B.obj N.obj, saturatedSections A.E)
    (S : EPI.ExtRow B.obj N.obj) [S.E.IsQuasicoherent]
    {w : ℕ → ℕ} (k : Monotone w) (s : ∀ i, w (i+1) ≤ w i + 3)
    (L : InvertibleSheaf X) (m : ℕ) :
    ∃ U : LineExtension.Rows M, weightedDim K M p.ker L w m U ≤ count K S p.ker w m L.obj := by
  obtain ⟨a,b,c⟩ := z
  obtain ⟨_,_,H,x,y,_,j,h,f⟩ := polar_pair (B:=B) (N:=N) K (p.ker^3) R p g t a c b r S
  let D₀ := pole B H
  let _ : (cokernel (polar B H)).IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel _
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X D₀.E :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso
      ((withPole H).tensorProductObjIso B) ((withPole H).tensorProduct B).property
  let _ : D₀.E.IsQuasicoherent := by
    change ((withPole H).obj ⊗ B.obj).IsQuasicoherent
    infer_instance
  rw [count_same K p.ker S (D₀.along y) j]
  exact reduce_one (B:=B) (N:=N) (M:=M) K p D₀ x hp g e d h f
    (fun i => l (D₀.along i)) y k s L m
end Presented
end

section
/-! A local pair stays independent on every residue field -/
namespace Presented

theorem fibre_basis [V.IsQuasicoherent] (h : IsAffineOpen U)
    (b : Pair V U) {Y : Scheme.{u}} (g : Y ⟶ X) [IsAffine Y] (v : ⊤ ≤ g ⁻¹ᵁ U) :
    ∃ e : Pair ((Scheme.Modules.pullback g).obj V) ⊤,
      ∀ i, e i = g.pullbackSectionsLE V U ⊤ v (b i) := by
  let : Algebra Γ(X,U) Γ(Y,⊤) := (g.appLE U ⊤ v).hom.toAlgebra
  let : Module Γ(X,U) Γ((Scheme.Modules.pullback g).obj V,⊤) :=
    Module.compHom _ (algebraMap Γ(X,U) Γ(Y,⊤))
  have : IsScalarTower Γ(X,U) Γ(Y,⊤) Γ((Scheme.Modules.pullback g).obj V,⊤) :=
    .of_algebraMap_smul fun _ _ => rfl
  let φ : Γ(V,U) →ₗ[Γ(X,U)] Γ((Scheme.Modules.pullback g).obj V,⊤) :=
    { toFun := g.pullbackSectionsLE V U ⊤ v
      map_add' := map_add _
      map_smul' := (g.pullbackSectionsLE V U ⊤ v).map_smulₛₗ }
  have hφ : IsBaseChange Γ(Y,⊤) φ :=
    g.isBaseChange_pullbackSectionsLE V h (isAffineOpen_top Y) v (fun _ => rfl) φ (fun _ => rfl)
  let d : Module.Basis Bool Γ(X,U) Γ(V,U) := b
  let e : Module.Basis Bool Γ(Y,⊤) Γ((Scheme.Modules.pullback g).obj V,⊤) := hφ.basis d
  have p : ∀ i, e i = φ (d i) := fun i => hφ.basis_apply d i
  exact ⟨e,p⟩
end Presented
end

section
/-! The defining section of an ordinary extension vanishes nowhere -/
namespace Presented

theorem free_unit {i : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : i ≫ q = 0}
    (a : (ShortComplex.mk i q z).ShortExact) :
    zeroFree V (i.app ⊤ (1 : Γ(X,⊤))) := by
  have _ := row_qc (M:=M) a
  intro x u
  let g := X.fromSpecResidueField x
  rw [← g.pullbackSectionsLE_top] at u
  have j := (pull_unit_iff g i).mpr u
  obtain ⟨O,k,h,_,⟨n⟩⟩ := line_affine M (Opens.mem_top x)
  obtain ⟨b,t⟩ := adapted_exists a k (unitFrame O) n
  have v : ⊤ ≤ g ⁻¹ᵁ O := fun y _ => by
    change (X.fromSpecResidueField x) y ∈ O
    rwa [X.fromSpecResidueField_apply]
  obtain ⟨e,r⟩ := fibre_basis (V:=V) k b g v
  apply e.ne_zero false
  rw [r,← t.includes,← Scheme.Hom.pullbackSectionsLE_naturality,j]
  rfl
end Presented
end

section
/-! It suffices to realize the negative subline in a single ordinary four-dimensional centre -/
namespace Presented

variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (R : EPI.ExtRow B.obj N.obj)

theorem from_reflag [IsAlgClosed K] [Infinite K] (p : Spec (.of K) ⟶ X)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _) (g : HasGenus (X ↘ Spec (.of K)) 2)
    (d : M.eulerDegree K = 9) (t : B.eulerDegree K < 0)
    {i : 𝟙_ X.Modules ⟶ R.E} {q : R.E ⟶ M.obj} {z : i ≫ q = 0}
    (a : (ShortComplex.mk i q z).ShortExact)
    (h : (Scheme.Modules.pullback (p.ker^3).subschemeι).map (R.i ≫ q) = 0)
    (r : finrank K (markedKernel K (p.ker^3) q) = 4)
    (l : ∀ A : EPI.ExtRow B.obj N.obj, saturatedSections A.E)
    (S : EPI.ExtRow B.obj N.obj) [S.E.IsQuasicoherent]
    {w : ℕ → ℕ} (k : Monotone w) (s : ∀ i, w (i+1) ≤ w i + 3)
    (L : InvertibleSheaf X) (m : ℕ) :
    ∃ U : LineExtension.Rows M, weightedDim K M p.ker L w m U ≤ count K S p.ker w m L.obj := by
  let O : InvertibleSheaf X := ⟨𝟙_ X.Modules,inferInstance⟩
  let e : B.obj ⊗ N.obj ≅ M.obj := wedgeIso (L:=B) (N:=N) R.short ≪≫
    (wedgeIso (L:=O) (N:=M) a).symm ≪≫ (λ_ M.obj)
  have u := same_marked (B:=B) (N:=N) (M:=M) K (J:=p.ker) ⟨p,hp,rfl⟩ 3 a R.short h
  refine from_centre (B:=B) (N:=N) (M:=M) K R p hp g e d t (by rw [u,r])
    ⟨i.app ⊤ (1 : Γ(X,⊤)),?_,free_unit (M:=M) a⟩ l S k s L m
  rw [← marked_mem (K:=K),u,marked_mem]
  unfold projectedZero
  rw [Scheme.Hom.pullbackSectionsLE_naturality]
  have f : q.app ⊤ (i.app ⊤ (1 : Γ(X,⊤))) = 0 :=
    congrArg (fun y : 𝟙_ X.Modules ⟶ M.obj => y.app ⊤ (1 : Γ(X,⊤))) z
  rw [f,map_zero]
end Presented
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
