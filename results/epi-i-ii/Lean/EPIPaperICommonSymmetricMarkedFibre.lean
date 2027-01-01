import EPIPaperICommonSymmetricFourAtCentre
import EPIPaperICommonApplicationFirstMotionCriterion

/-! Comparison of marked kernels and detection of the centre on the actual fibres -/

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

section
/-! The marked kernel depends only on the projected direction along the chosen subscheme -/
namespace Presented

theorem factor {i : A ⟶ W} {q : W ⟶ V} {z : i ≫ q = 0}
    (d : (ShortComplex.mk i q z).ShortExact) (f : W ⟶ T)
    (r : (Scheme.Modules.pullback I.subschemeι).map (i ≫ f) = 0) :
    ∃ l, (Scheme.Modules.pullback I.subschemeι).map q ≫ l =
      (Scheme.Modules.pullback I.subschemeι).map f := by
  let F := Scheme.Modules.pullback I.subschemeι
  have h : F.map i ≫ F.map f = 0 := by rw [← F.map_comp]; exact r
  obtain ⟨l,j⟩ := CokernelCofork.IsColimit.desc'
    (CokernelCofork.mapIsColimit _ d.gIsCokernel F) (F.map f) h
  exact ⟨l,j⟩

theorem marked_le {i : A ⟶ W} {q : W ⟶ V} {z : i ≫ q = 0}
    (d : (ShortComplex.mk i q z).ShortExact) (f : W ⟶ T)
    (r : (Scheme.Modules.pullback I.subschemeι).map (i ≫ f) = 0) :
    markedKernel K I q ≤ markedKernel K I f := by
  obtain ⟨l,h⟩ := factor I d f r
  intro s p
  have a := (marked_mem I q s).mp p
  apply (marked_mem I f s).mpr
  unfold projectedZero at *
  rw [← h,Hom.comp_app,ConcreteCategory.comp_apply,a,map_zero]
end Presented
end

section
/-! Equality of both projected kernels under agreement of the two sublines -/
namespace Presented

variable {J : X.IdealSheafData} [IsSeparated (X ↘ Spec (.of K))]
variable {i : 𝟙_ X.Modules ⟶ W} {q : W ⟶ M.obj} {z : i ≫ q = 0}
  {j : B.obj ⟶ W} {r : W ⟶ N.obj} {u : j ≫ r = 0}

theorem same_marked (P : RationalSection K J) (n : ℕ)
    (a : (ShortComplex.mk i q z).ShortExact) (d : (ShortComplex.mk j r u).ShortExact)
    (t : (Scheme.Modules.pullback (J^n).subschemeι).map (j ≫ q) = 0) :
    markedKernel K (J^n) r = markedKernel K (J^n) q := by
  have e := direction_back (M:=M) (D:=B) (L:=N) a P d n t
  exact le_antisymm (marked_le K (J^n) d q t) (marked_le K (J^n) a r e)
end Presented
end

section
/-! Off the auxiliary pole the two readings detect the fibre of the original bundle -/
namespace Presented

variable {Y : Scheme.{u}} (g : Y ⟶ X)

theorem fibre_zero (h : IsIso ((Scheme.Modules.pullback g).map D.i))
    (s : Γ((D.along b).E,⊤))
    (f : g.pullbackSectionsLE (D.E) ⊤ ⊤ g.preimage_top.ge ((first D b).app ⊤ s) = 0)
    (r : g.pullbackSectionsLE (V) ⊤ ⊤ g.preimage_top.ge ((D.along b).p.app ⊤ s) = 0) :
    g.pullbackSectionsLE (D.along b).E ⊤ ⊤ g.preimage_top.ge s = 0 := by
  let G := Scheme.Modules.pullback g
  let R := D.along b
  have i : IsIso (G.map D.i) := h
  have p : G.map R.i ≫ G.map (first D b) = G.map D.i :=
    (G.map_comp R.i (first D b)).symm.trans (congrArg G.map (D.into_fst b))
  have a : Mono (G.map R.i) := mono_of_mono_fac p
  have ex := R.short.exact.map_of_epi_of_preservesCokernel G R.short.epi_g inferInstance
  have e := ex.map_of_mono_of_preservesKernel (sectionsFunctor (⊤ : Y.Opens)) a inferInstance
  let x := g.pullbackSectionsLE (R.E) ⊤ ⊤ g.preimage_top.ge s
  have z : (G.map R.p).app ⊤ x = 0 :=
    (g.pullbackSectionsLE_naturality _ ⊤ ⊤ g.preimage_top.ge (R.p) s).trans r
  have y : (G.map (first D b)).app ⊤ x = 0 :=
    (g.pullbackSectionsLE_naturality _ ⊤ ⊤ g.preimage_top.ge (first D b) s).trans f
  obtain ⟨w,l⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp e x).mp z
  change (G.map R.i).app ⊤ w = x at l
  have j : (G.map D.i).app ⊤ w = 0 := by
    rw [← p,Hom.comp_app]
    exact (congrArg ((G.map (first D b)).app ⊤) l).trans y
  have k : w = 0 := (ConcreteCategory.bijective_of_isIso ((G.map D.i).app ⊤)).injective
    (j.trans (map_zero _).symm)
  exact l.symm.trans ((congrArg ((G.map R.i).app ⊤) k).trans (map_zero _))

theorem centre_of_section (s : Γ((D.along b).E,⊤)) (w : projectedZero I (D.along b).p s)
    (e : zeroFree (D.along b).E s)
    (r : ∀ x : X, let u := X.fromSpecResidueField x
      IsIso ((Scheme.Modules.pullback u).map D.i) ∨
        u.pullbackSectionsLE V ⊤ ⊤ u.preimage_top.ge ((D.along b).p.app ⊤ s) ≠ 0) :
    centre D b I := by
  refine ⟨s,w,fun x => ?_⟩
  rcases r x with t|t
  · apply or_iff_not_imp_left.mpr
    intro i j
    apply e x
    rw [← (X.fromSpecResidueField x).pullbackSectionsLE_top]
    exact fibre_zero D b _ t s (not_ne_iff.mp i) j
  exact Or.inr t
end Presented
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
