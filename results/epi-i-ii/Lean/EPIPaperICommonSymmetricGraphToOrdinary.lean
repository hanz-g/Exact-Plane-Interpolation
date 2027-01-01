import EPIPaperICommonSymmetricGraphFreeSection
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact

/-! Transfer from a pole presentation with arbitrary kernel line to the original ten-dimensional family -/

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
attribute [local instance] Presented.split_qc Presented.pull_qc

section
/-! Intersect two local conditions in one actual affine line of presentations -/
namespace Presented

theorem meet_near [Infinite K] {F G : (σ → K) → Prop} {a b : σ → K}
    (h : ∀ᶠ t in around a, F t) (k : ∀ᶠ t in around b, G t) :
    ∃ t, F t ∧ G t := by
  obtain ⟨p,x,i⟩ := principal.mp h
  obtain ⟨r,y,j⟩ := principal.mp k
  have hp : p ≠ 0 := fun e => x (by rw [e,map_zero])
  have hr : r ≠ 0 := fun e => y (by rw [e,map_zero])
  by_contra f
  apply mul_ne_zero hp hr
  apply MvPolynomial.funext
  intro t
  rw [map_mul,map_zero]
  by_contra h
  exact f ⟨t,i t (left_ne_zero_of_mul h),j t (right_ne_zero_of_mul h)⟩

theorem line (c : V ⟶ T) (t : Unit → K) :
    translated b (fun _ => c-b) 0 {()} t = translated c (fun _ => c-b) 1 {()} t := by
  have e : t () = (t () - 1) + 1 := (sub_add_cancel _ _).symm
  simp only [translated,Finset.sum_singleton,Pi.zero_apply,Pi.one_apply,sub_zero]
  conv_lhs => rw [e,map_add,map_one,globalSectionsSmul_add,globalSectionsSmul_one,
    Preadditive.comp_add,Category.comp_id]
  abel
end Presented
end

section
/-! Realize a rank no worse than a given example by a row admitting an ordinary marked section -/
namespace Presented

abbrev count (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (R : EPI.ExtRow A V) [R.E.IsQuasicoherent] (J : X.IdealSheafData)
    (w : ℕ → ℕ) (m : ℕ) (L : X.Modules) : ℕ :=
  finrank K (actualSaturatedWeightedSections (K:=K) R.i R.p J w m L)

variable [he : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X D.E]
  [hv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X V]
variable [IsProper (X ↘ Spec (.of K))]
  [Module.Finite K Γ(T,⊤)] [Module.Finite K (jetTarget I V)]
variable [A.IsQuasicoherent] [V.IsQuasicoherent] [T.IsQuasicoherent]
  [D.E.IsQuasicoherent] [L.IsQuasicoherent]

theorem improve [Infinite K] (c : V ⟶ T) (q : covered D V L)
    (h : Function.Surjective (equations D b K I)) (e : freePair D b K I)
    (J : X.IdealSheafData) {w : ℕ → ℕ} (k : Monotone w) (m : ℕ) :
    ∃ f : V ⟶ T, direction (D.along f).p I ∧
      count K (D.along f) J w m L ≤ count K (D.along c) J w m L := by
  let u : Unit → (V ⟶ T) := fun _ => c-b
  have l := direction_near D b u (0 : Unit → K) I {()} h e
  have r := upper D c J u (1 : Unit → K) q k m {()}
  obtain ⟨t,s,d⟩ := meet_near l r
  refine ⟨translated b u 0 {()} t,s,?_⟩
  rw [show translated b u 0 {()} t = translated c u 1 {()} t from line b c t]
  exact d
end Presented
end

section
/-! The quotient of a saturated section is canonically of the required determinant type -/
namespace Presented

def wedgeIso {L N : InvertibleSheaf X} {i : L.obj ⟶ W} {q : W ⟶ N.obj} {z : i ≫ q = 0}
    (h : (ShortComplex.mk i q z).ShortExact) :
    (L.obj ⊗ N.obj) ≅ (_root_.SheafOfModules.exteriorPower X.sheaf 2).obj W :=
  (((_root_.SheafOfModules.exteriorPowerOneIso X.sheaf).app L.obj).symm ⊗ᵢ
    ((_root_.SheafOfModules.exteriorPowerOneIso X.sheaf).app N.obj).symm) ≪≫
    FiniteLocallyFreeSheaf.exteriorPowerShortExactIso
      (E:=(InvertibleSheaf.toFixedRankOne X).obj L)
      (G:=(InvertibleSheaf.toFixedRankOne X).obj N) h

theorem change_quotient {i : A ⟶ W} {q : W ⟶ V} {z : i ≫ q = 0}
    (h : (ShortComplex.mk i q z).ShortExact) (e : V ≅ T) :
    extendsTo i T := by
  have p : i ≫ q ≫ e.hom = 0 := by rw [← Category.assoc,z,Limits.zero_comp]
  let j : ShortComplex.mk _ _ z ≅ ShortComplex.mk _ _ p :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e
      ((Category.id_comp _).trans (Category.comp_id _).symm) (Category.id_comp _)
  exact ⟨_,p,ShortComplex.shortExact_of_iso j h⟩
end Presented
end

section
/-! A section with a line quotient re-presents the bundle as an extension with trivial kernel -/
namespace Presented

open EPI.ActualNormalConnecting
variable {B N M : InvertibleSheaf X} (R : EPI.ExtRow B.obj N.obj)

theorem ordinary (e : B.obj ⊗ N.obj ≅ M.obj) (p : direction R.p I)
    (a : saturatedSections R.E) :
    ∃ (i : 𝟙_ X.Modules ⟶ R.E) (q : R.E ⟶ M.obj) (z : i ≫ q = 0),
      (ShortComplex.mk _ _ z).ShortExact ∧
      (Scheme.Modules.pullback I.subschemeι).map (i ≫ R.p) = 0 := by
  obtain ⟨s,h,v⟩ := p
  obtain ⟨U,u,k,c⟩ := a s v
  let O : InvertibleSheaf X := ⟨𝟙_ X.Modules,inferInstance⟩
  let r : U.obj ≅ M.obj := (λ_ U.obj).symm ≪≫ wedgeIso (L:=O) (N:=U) c ≪≫
    (wedgeIso (L:=B) (N:=N) R.short).symm ≪≫ e
  obtain ⟨q,z,m⟩ := change_quotient c r
  refine ⟨_,q,z,m,?_⟩
  rw [pull_unit_iff]
  change I.subschemeι.pullbackSectionsLE N.obj ⊤ ⊤ I.subschemeι.preimage_top.ge
    (R.p.app ⊤ ((arrowOf R.E s).app ⊤ (1 : Γ(X,⊤)))) = 0
  rw [value_arrow,← Scheme.Hom.pullbackSectionsLE_naturality]
  exact h
end Presented
end

section
/-! Keeping the weighted section space when changing the degree of the subline -/
namespace Presented

open EPI.ActualNormalConnecting
variable {B N M : InvertibleSheaf X} (R : EPI.ExtRow B.obj N.obj)

open Branch
variable {J : X.IdealSheafData} [IsSeparated (X ↘ Spec (.of K))]

theorem keep [R.E.IsQuasicoherent] (p : RationalSection K J) {n : ℕ}
    (e : B.obj ⊗ N.obj ≅ M.obj) (z : direction R.p (J^n)) (a : saturatedSections R.E)
    {w : ℕ → ℕ} (k : Monotone w) (s : ∀ i, w (i+1) ≤ w i + n) :
    ∃ S : LineExtension.Rows M, ∀ (L : InvertibleSheaf X) (m : ℕ),
      weightedDim K M J L w m S = count K R J w m L.obj := by
  obtain ⟨i,q,h,g,u⟩ := ordinary (B:=B) (N:=N) (J^n) R e z a
  let C : InvertibleSheaf X := ⟨𝟙_ X.Modules,inferInstance⟩
  refine ⟨⟨R.E,i,q,h,g⟩,fun L m => ?_⟩
  have t : sections K i q J w m L.obj =
      actualSaturatedWeightedSections (K:=K) R.i R.p J w m L.obj := by
    ext y
    change y ∈ weighted i q J w m L.obj ↔ y ∈ weighted R.i R.p J w m L.obj
    rw [weighted_by_direction (D:=C) (M:=M) (D':=B) (M':=N) p L g R.short u k s m]
  change finrank K (sections K i q J w m L.obj) = _
  rw [t]
end Presented
end

section
/-! Rank bounds descend from negative subline presentations to extensions with kernel O -/
namespace Presented

open Branch EPI.ActualNormalConnecting
variable {B N M : InvertibleSheaf X} (D₀ : EPI.ExtRow B.obj T)
  (x y : N.obj ⟶ T) {J : X.IdealSheafData} {n : ℕ}
variable [(J^n).subscheme.Over (Spec (.of K))] [(J^n).subschemeι.IsOver (Spec (.of K))]
  [IsProper (X ↘ Spec (.of K))] [T.IsQuasicoherent] [D₀.E.IsQuasicoherent]
  [he : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X D₀.E]
  [Module.Finite K Γ(T,⊤)] [Module.Finite K (jetTarget (J^n) N.obj)]

theorem transfer [Infinite K] (p : RationalSection K J)
    (e : B.obj ⊗ N.obj ≅ M.obj) (h : Function.Surjective (equations D₀ x K (J^n)))
    (r : freePair D₀ x K (J^n)) (l : ∀ f : N.obj ⟶ T, saturatedSections (D₀.along f).E)
    {w : ℕ → ℕ} (k : Monotone w) (s : ∀ i, w (i+1) ≤ w i + n) (L : InvertibleSheaf X)
    (m : ℕ) :
    ∃ S : LineExtension.Rows M, weightedDim K M J L w m S ≤ count K (D₀.along y) J w m L.obj := by
  have c : covered D₀ N.obj L.obj := patches D₀
  obtain ⟨f,a,t⟩ := improve D₀ x (J^n) y c h r J k m
  obtain ⟨S,d⟩ := keep (B:=B) (N:=N) (D₀.along f) p e a (l f) k s
  exact ⟨S,(d L m).le.trans t⟩
end Presented
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
