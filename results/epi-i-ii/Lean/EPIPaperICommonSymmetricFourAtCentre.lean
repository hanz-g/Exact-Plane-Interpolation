import EPIPaperICommonSymmetricGraphToOrdinary

/-! A four-dimensional marked kernel suffices to reduce an auxiliary test to ordinary extensions -/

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
open TauCeti.AlgebraicGeometry.Scheme.Modules
attribute [local instance] cohomologyBaseModule
open EPI.ActualNormalConnecting Branch
variable (K)

section
/-! The marked kernel controls the kernel of the affine matching operator -/
namespace Presented

def readSection :
    Γ((D.along b).E,⊤) →ₗ[K] Γ(D.E,⊤) × Γ(V,⊤) :=
  (linear K (first D b)).prod (linear K (D.along b).p)

theorem kernel_le :
    LinearMap.ker (equations D b K I) ≤
      (markedKernel K I (D.along b).p).map (readSection D b K) := by
  intro y h
  have t : equations D b K I y = 0 := h
  have k : D.p.app ⊤ y.1 - b.app ⊤ y.2 = 0 := congrArg Prod.fst t
  obtain ⟨s,i,j⟩ := Lift.components D b _ _ (sub_eq_zero.mp k)
  refine ⟨s,?_,Prod.ext i j⟩
  apply (marked_mem (K:=K) I _ _).mpr
  unfold projectedZero
  rw [Scheme.Hom.pullbackSectionsLE_naturality,j]
  exact congrArg Prod.snd t

theorem onto [Module.Finite K Γ(D.E,⊤)] [Module.Finite K Γ(V,⊤)] [Module.Finite K Γ(T,⊤)]
    [Module.Finite K (jetTarget I V)] [Module.Finite K (markedKernel K I (D.along b).p)]
    (d : finrank K Γ(T,⊤) + finrank K (jetTarget I V) +
        finrank K (markedKernel K I (D.along b).p) ≤ finrank K Γ(D.E,⊤) + finrank K Γ(V,⊤)) :
    Function.Surjective (equations D b K I) := by
  have l := Submodule.finrank_mono (kernel_le D b K I)
  have k := l.trans (Submodule.finrank_map_le _ _)
  have z := (equations D b K I).finrank_range_add_finrank_ker
  rw [finrank_prod] at z
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rw [finrank_prod]
  omega
end Presented
end

section
/-! The Euler index seven depends only on the determinant, irrespective of the kernel degree -/
namespace Presented

open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  {B N M : InvertibleSheaf X} (p : Spec (.of K) ⟶ X)

theorem seven (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2)
    (e : B.obj ⊗ N.obj ≅ M.obj) (d : M.eulerDegree K = 9) :
    finrank K (Cohomology B.obj 1) + 7 ≤ finrank K (Cohomology B.obj 0) + finrank K Γ(N.obj,⊤) := by
  obtain ⟨m,n⟩ := g
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) := m
  let _ : RelativeDimensionLE 1 (X ↘ Spec (.of K)) := relativeDimensionLE_of_smoothOfRelativeDimension 1 _
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  have w := eulerCharBelow_trivial_eq_one_sub_genus K (s:=p) hp
  have u := w.trans (congrArg (fun i : ℕ => 1 - (i : ℤ)) n)
  have y : B.eulerDegree K + N.eulerDegree K = 9 := by
    rw [← InvertibleSheaf.eulerDegree_tensorProduct]
    exact (InvertibleSheaf.eulerDegree_congr K ((B.tensorProductObjIso N) ≪≫ e)).trans d
  rw [InvertibleSheaf.eulerDegree,InvertibleSheaf.eulerDegree,u,
    eulerCharBelow_two,eulerCharBelow_two] at y
  rw [← (cohomologyZeroBaseLinearEquiv K X N.obj).finrank_eq]
  clear d u w n
  omega
end Presented
end

section
/-! The source beats the matching and jet equations by at least four -/
namespace Presented

open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  {B N M : InvertibleSheaf X} (p : Spec (.of K) ⟶ X)
variable (D₀ : EPI.ExtRow B.obj T) (x : N.obj ⟶ T)
  [he : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X D₀.E]
theorem graph_size (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2)
    (e : B.obj ⊗ N.obj ≅ M.obj) (d : M.eulerDegree K = 9) :
    Module.Finite K Γ(D₀.E,⊤) ∧ Module.Finite K Γ(N.obj,⊤) ∧ Module.Finite K Γ(T,⊤) ∧
      finrank K Γ(T,⊤) + 7 ≤ finrank K Γ(D₀.E,⊤) + finrank K Γ(N.obj,⊤) := by
  let _ : Module.Finite K (Cohomology D₀.E 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K (⟨D₀.E,he⟩ : InvertibleSheaf X).obj 0
  let _ := Scheme.Modules.finite_cohomology_of_isProper K B.obj 1
  let _ := Scheme.Modules.finite_cohomology_of_isProper K N.obj 0
  obtain ⟨t,r⟩ := row_bound (K:=K) D₀.i D₀.p D₀.short
  have y := seven (B:=B) (N:=N) (M:=M) K p hp g e d
  exact ⟨Module.Finite.equiv (cohomologyZeroBaseLinearEquiv K X _),
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv K X _),t,by omega⟩
end Presented
end

section
/-! Surjectivity follows from the four-dimensional kernel alone -/
namespace Presented

open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  {B N M : InvertibleSheaf X} (p : Spec (.of K) ⟶ X)
variable (D₀ : EPI.ExtRow B.obj T) (x : N.obj ⟶ T)
  [he : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X D₀.E]
theorem regular_centre (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2)
    (e : B.obj ⊗ N.obj ≅ M.obj) (d : M.eulerDegree K = 9)
    (r : finrank K (markedKernel K (p.ker^3) (D₀.along x).p) = 4) :
    let J := p.ker^3
    let _ : J.subscheme.Over (Spec (.of K)) := ⟨J.subschemeι ≫ (X ↘ Spec (.of K))⟩
    let _ : J.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
    Module.Finite K Γ(T,⊤) ∧ Module.Finite K (jetTarget J N.obj) ∧
      Function.Surjective (equations D₀ x K J) := by
  intro J _ _
  obtain ⟨f,l,t,h⟩ := graph_size (B:=B) (N:=N) (M:=M) K p D₀ hp g e d
  obtain ⟨i,u⟩ := count_line_jet J p hp 3 (by decide) rfl N
  let _ : Module.Finite K (markedKernel K J (D₀.along x).p) :=
    Module.finite_of_finrank_pos (by change 0 < finrank K (markedKernel K (p.ker^3) _); rw [r]; decide)
  refine ⟨t,i,onto D₀ x K J ?_⟩
  change finrank K (markedKernel K J (D₀.along x).p) = 4 at r
  omega
end Presented
end

section
/-! An intrinsic criterion at one point of any fixed-kernel family -/
namespace Presented

variable {B N : InvertibleSheaf X}
variable (D₀ : EPI.ExtRow B.obj T) (x : N.obj ⟶ T)
  [he : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X D₀.E]
/-- The section is read by two fixed line bundles. The two readings must have no common zero. -/
def centre (D : EPI.ExtRow A T) (b : V ⟶ T) (I : X.IdealSheafData) : Prop :=
  ∃ s : Γ((D.along b).E,⊤), projectedZero I (D.along b).p s ∧
    ∀ x : X, let u := X.fromSpecResidueField x
      u.pullbackSectionsLE D.E ⊤ ⊤ u.preimage_top.ge ((first D b).app ⊤ s) ≠ 0 ∨
      u.pullbackSectionsLE V ⊤ ⊤ u.preimage_top.ge ((D.along b).p.app ⊤ s) ≠ 0

theorem centre.free (h : centre D₀ x I) : freePair D₀ x K I := by
  obtain ⟨s,e,n⟩ := h
  refine ⟨⟨(first D₀ x).app ⊤ s,(D₀.along x).p.app ⊤ s⟩,Prod.ext ?_ ?_,?_⟩
  · apply sub_eq_zero.mpr
    exact congrArg (fun f => (f : (D₀.along x).E ⟶ T).app ⊤ s)
      (Limits.pullback.condition (f:=D₀.p) (g:=x))
  · unfold projectedZero at e
    rw [Scheme.Hom.pullbackSectionsLE_naturality] at e
    exact e
  intro a
  exact (n a).imp
    (mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ (Opens.mem_top a)).mpr
    (mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ (Opens.mem_top a)).mpr
end Presented
end

section
/-! Reduction of a pure test to an ordinary extension using a regular four-dimensional centre -/
namespace Presented

open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  {B N M : InvertibleSheaf X} (p : Spec (.of K) ⟶ X)
variable (D₀ : EPI.ExtRow B.obj T) (x : N.obj ⟶ T)
  [he : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X D₀.E]
variable [T.IsQuasicoherent] [D₀.E.IsQuasicoherent]

theorem reduce_one [Infinite K] (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2)
    (e : B.obj ⊗ N.obj ≅ M.obj) (d : M.eulerDegree K = 9)
    (r : finrank K (markedKernel K (p.ker^3) (D₀.along x).p) = 4)
    (z : centre D₀ x (p.ker^3))
    (l : ∀ f : N.obj ⟶ T, saturatedSections (D₀.along f).E)
    (y : N.obj ⟶ T) {w : ℕ → ℕ} (k : Monotone w) (s : ∀ i, w (i+1) ≤ w i + 3)
    (L : InvertibleSheaf X) (m : ℕ) :
    ∃ S : LineExtension.Rows M,
      weightedDim K M p.ker L w m S ≤ count K (D₀.along y) p.ker w m L.obj := by
  let J := p.ker^3
  let _ : J.subscheme.Over (Spec (.of K)) := ⟨J.subschemeι ≫ (X ↘ Spec (.of K))⟩
  let _ : J.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  obtain ⟨t,i,h⟩ := regular_centre (B:=B) (N:=N) (M:=M) K p D₀ x hp g e d r
  exact transfer (B:=B) (N:=N) (M:=M) D₀ x y ⟨p,hp,rfl⟩ e h
    (centre.free (B:=B) (N:=N) K J D₀ x z) l k s L m
end Presented
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
