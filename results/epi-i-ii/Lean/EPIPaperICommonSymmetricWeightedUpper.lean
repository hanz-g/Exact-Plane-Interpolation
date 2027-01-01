import EPIPaperICommonSymmetricGraphDetection
import EPIPaperICommonSymmetricFinite

/-! Semicontinuity of actual twisted weighted binary powers by local lifting in a split bundle -/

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
attribute [local instance] Presented.split_qc Presented.pull_qc

section
/-! Affine graph charts form a basis as soon as the four relevant sheaves are invertible -/
namespace Presented

def covered (V L : X.Modules) : Prop :=
  ∀ (O : X.Opens) (x : X), x ∈ O →
    ∃ U : X.Opens, x ∈ U ∧ U ≤ O ∧ Nonempty (Patch D V L U)

open TauCeti.AlgebraicGeometry in
theorem patches [V.IsQuasicoherent] [D.E.IsQuasicoherent]
    [ha : SheafOfModules.isInvertible X A] [he : SheafOfModules.isInvertible X D.E]
    [hv : SheafOfModules.isInvertible X V] [hl : SheafOfModules.isInvertible X L] :
    covered D V L := by
  intro O x h
  obtain ⟨C,hc,⟨l⟩⟩ := line_around (X:=X) ⟨L,hl⟩ x
  obtain ⟨G,hg,⟨e⟩⟩ := line_around (X:=X) ⟨A,ha⟩ x
  obtain ⟨P,hp,⟨w⟩⟩ := line_around (X:=X) ⟨D.E,he⟩ x
  obtain ⟨Z,k,j,d,⟨q⟩⟩ := line_affine (X:=X) ⟨V,hv⟩
    (show x ∈ (G ⊓ C) ⊓ (P ⊓ O) from ⟨⟨hg,hc⟩,hp,h⟩)
  refine ⟨Z,j,d.trans (inf_le_right.trans inf_le_right),patch D k ?_ ?_ q ?_⟩
  · exact e.restrict (homOfLE (d.trans (inf_le_left.trans inf_le_left)))
  · exact w.restrict (homOfLE (d.trans (inf_le_right.trans inf_le_left)))
  · exact l.restrict (homOfLE (d.trans (inf_le_left.trans inf_le_right)))
end Presented
end

section
/-! Injectivity on every open by restriction to the graph basis -/
namespace Presented

variable [A.IsQuasicoherent] [V.IsQuasicoherent] [D.E.IsQuasicoherent] [T.IsQuasicoherent]
variable (I : X.IdealSheafData) {u : ℕ → ℕ}

theorem monic (c : covered D V L) (m : ℕ) (O : X.Opens) :
    Function.Injective ((project (embed D b) m L).app O) := by
  intro x y h
  choose U hx k p using (fun i : O => c O i.val i.property)
  have w : O ≤ ⨆ i, U i :=
    fun x hx' => Opens.mem_iSup.mpr ⟨⟨x,hx'⟩,hx _⟩
  let F := symPow (D.along b).E m ⊗ L
  refine TopCat.Sheaf.eq_of_locally_eq'
    (⟨F.presheaf,F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    U O (fun i => homOfLE (k i)) w x y ?_
  intro i
  obtain ⟨C⟩ := p i
  obtain ⟨z,d,_,_,t⟩ := patch_triangle D b C
  apply t.monic C.aff C.twist m
  rw [Hom.naturality_apply,Hom.naturality_apply,h]

theorem projected_near (c : covered D V L) {s : Γ(symPow (D.E ⊞ V) m ⊗ L,⊤)}
    (h : satisfies D b I u s) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ y : Γ(symPow (D.along b).E m ⊗ L,U),
      (project (embed D b) m L).app U y = (symPow (D.E ⊞ V) m ⊗ L).presheaf.map U.leTop.op s := by
  obtain ⟨U,xu,_,⟨C⟩⟩ := c ⊤ x trivial
  obtain ⟨z,d,e,_,t⟩ := patch_triangle D b C
  obtain ⟨y,q,_⟩ := (t.test C.aff C.twist I u s).mp (h U C z e)
  exact ⟨U,xu,y,q⟩
end Presented
end

section
/-! Local preimages of a monic sheaf map glue, with no separatedness hypothesis -/
namespace Presented

theorem glue_lifts (f : W ⟶ T) (d : ∀ O, Function.Injective (f.app O)) (s : Γ(T,⊤))
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ y : Γ(W,U),
      f.app U y = T.presheaf.map U.leTop.op s) :
    ∃ t : Γ(W,⊤), f.app ⊤ t = s := by
  choose O hx v p using h
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨W.presheaf,W.isSheaf⟩
  let G : TopCat.Sheaf AddCommGrpCat X := ⟨T.presheaf,T.isSheaf⟩
  have c : (⊤ : X.Opens) ≤ ⨆ x, O x := fun x _ => Opens.mem_iSup.mpr ⟨x,hx x⟩
  have r : TopCat.Presheaf.IsCompatible W.presheaf O v := by
    intro i j
    apply d
    rw [Hom.naturality_apply,Hom.naturality_apply,p i,p j]
    exact (nested T s _ _ (O i ⊓ O j).leTop).trans (nested T s _ _ (O i ⊓ O j).leTop).symm
  obtain ⟨t,g,_⟩ := F.existsUnique_gluing' O ⊤ (fun x => (O x).leTop) c v r
  refine ⟨t,G.eq_of_locally_eq' O ⊤ (fun x => (O x).leTop) c _ _ ?_⟩
  intro i
  exact ((f.naturality_apply (O i).leTop t).symm.trans
    ((congrArg (f.app (O i)) (g i)).trans (p i)))
end Presented
end

section
/-! The glued section obeys the original flag in every adapted frame -/
namespace Presented

variable [A.IsQuasicoherent] [V.IsQuasicoherent] [D.E.IsQuasicoherent] [T.IsQuasicoherent]
variable (I : X.IdealSheafData) {u : ℕ → ℕ}

theorem allowed (c : covered D V L) (d : Monotone u)
    {s : Γ(symPow (D.E ⊞ V) m ⊗ L,⊤)} (h : satisfies D b I u s)
    {y : Γ(symPow (D.along b).E m ⊗ L,⊤)} (e : (project (embed D b) m L).app ⊤ y = s) :
    Allowed (D.along b).i (D.along b).p I u y := by
  intro O k a w g l i
  apply local_power I k _ _
  intro x _ hx
  obtain ⟨U,xu,j,⟨C⟩⟩ := c O x hx
  obtain ⟨z,f,q,v,t⟩ := patch_triangle D b C
  obtain ⟨r,p,hr⟩ := (t.test C.aff C.twist I u s).mp (h U C z q)
  have r₀ : r = (symPow (D.along b).E m ⊗ L).presheaf.map U.leTop.op y := by
    apply t.monic C.aff C.twist m
    rw [p,Hom.naturality_apply,e]
  rw [r₀] at hr
  exact ⟨U,C.aff,homOfLE j,xu,(restrict_test (homOfLE j) k C.aff g v l C.twist I d y).mp hr i⟩

variable (K)
theorem membership (c : covered D V L) (d : Monotone u)
    (s : Γ(symPow (D.E ⊞ V) m ⊗ L,⊤)) :
    s ∈ image D b K I u m L ↔ satisfies D b I u s := by
  refine ⟨necessary D b I u s,fun h => ?_⟩
  obtain ⟨y,e⟩ := glue_lifts (project (embed D b) m L) (monic D b c m) s
    (projected_near D b I c h)
  exact ⟨y,allowed D b I c d h e,e⟩
end Presented
end

section
/-! Finiteness of the fixed ambient space and preservation of dimension under graph inclusion -/
namespace Presented

variable [V.IsQuasicoherent] [D.E.IsQuasicoherent] (K)
open Module

theorem finite_space [IsProper (X ↘ Spec (.of K))] [L.IsQuasicoherent]
    (c : covered D V L) (m : ℕ) :
    Module.Finite K Γ(symPow (D.E ⊞ V) m ⊗ L,⊤) := by
  let F := symPow (D.E ⊞ V) m ⊗ L
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  have t : F.IsFiniteType := by
    apply isFiniteType_of_forall_exists_finite_sections
    intro x
    obtain ⟨U,h,_,⟨C⟩⟩ := c ⊤ x trivial
    exact ⟨U,C.aff,h,Module.Finite.equiv (localForm C.aff C.base C.twist m)⟩
  have p := (isPseudoCoherent_iff_isFiniteType F).mpr t
  have := p.isFinitePresentation
  have := finite_cohomology_of_isProper K F 0
  exact Module.Finite.equiv (cohomologyZeroBaseLinearEquiv K X _)

variable [A.IsQuasicoherent] [T.IsQuasicoherent]

theorem dimension (c : covered D V L) (I : X.IdealSheafData) (u : ℕ → ℕ) (m : ℕ) :
    finrank K (image D b K I u m L) =
      finrank K (actualSaturatedWeightedSections (K:=K) (D.along b).i (D.along b).p I u m L) :=
  (Submodule.equivMapOfInjective (linear K (project (embed D b) m L))
    (monic D b c m ⊤) _).finrank_eq.symm
end Presented
end

section
/-! Upper semicontinuity of actual weighted section dimensions on any affine pole family -/
namespace Presented

variable [A.IsQuasicoherent] [V.IsQuasicoherent] [D.E.IsQuasicoherent] [T.IsQuasicoherent]
variable (I : X.IdealSheafData) {u : ℕ → ℕ}
variable [IsProper (X ↘ Spec (.of K))] [L.IsQuasicoherent]
variable {σ : Type} (v : σ → (V ⟶ T)) (a : σ → K)
open Module

theorem upper (c : covered D V L) (d : Monotone u) (m : ℕ) (N : Finset σ) :
    ∀ᶠ t in around a,
      finrank K (actualSaturatedWeightedSections (K:=K) (D.along (translated b v a N t)).i
        (D.along (translated b v a N t)).p I u m L) ≤
      finrank K (actualSaturatedWeightedSections (K:=K) (D.along b).i (D.along b).p I u m L) := by
  let Y := fun t => image D (translated b v a N t) K I u m L
  have k : Y a = image D b K I u m L := by unfold Y; rw [translated_at]
  have := finite_space D K c m
  have h : ∀ᶠ t in around a, finrank K (Y t) ≤ finrank K (Y a) := by
    apply decreasing a Y
    intro x r
    rw [k,membership D b K I c d] at r
    exact separate D b v a I u N x r
  filter_upwards [h] with t g
  rw [k,dimension D b K c] at g
  rw [← dimension D _ K c]
  exact g
end Presented
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
