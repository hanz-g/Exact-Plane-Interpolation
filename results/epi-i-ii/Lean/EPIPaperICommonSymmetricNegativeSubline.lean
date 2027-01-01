import EPIPaperICommonSymmetricFreeLift

/-! Effective construction of negative lines and transfer to the ordinary extension locus -/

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
open EPI.NativeCurveFinitePointAvoidance
variable (R : EPI.ExtRow B.obj N.obj)
variable {C : InvertibleSheaf X}

section
/-! A zero after restriction and tensoring by a line already vanishes before the twist -/
namespace Presented

theorem untwist_zero {Y : Scheme.{u}} (g : Y ⟶ X) (C : InvertibleSheaf X) (f : V ⟶ W)
    (h : (Scheme.Modules.pullback g).map (f ▷ C.obj) = 0) :
    (Scheme.Modules.pullback g).map f = 0 := by
  let F := Scheme.Modules.pullback g
  let H : InvertibleSheaf Y := ⟨F.obj C.obj,
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback g C.obj⟩
  have : (tensorRight H.obj).IsEquivalence := by
    rw [← H.tensorRightDualEquivalence_inverse]
    infer_instance
  apply (tensorRight H.obj).map_injective
  rw [Functor.map_zero]
  change F.map f ▷ F.obj C.obj = 0
  apply (cancel_epi (Functor.OplaxMonoidal.δ F V C.obj)).mp
  apply (cancel_mono (Functor.LaxMonoidal.μ F W C.obj)).mp
  rw [Category.assoc,Limits.comp_zero,Limits.zero_comp,← Functor.Monoidal.map_whiskerRight]
  exact h

theorem untwist_vector (f : C.obj ⟶ V) (q : V ⟶ W)
    (h : (Scheme.Modules.pullback I.subschemeι).map
      (asVector (D:=C) f ≫ (clearLine C).map q) = 0) :
    (Scheme.Modules.pullback I.subschemeι).map (f ≫ q) = 0 := by
  unfold asVector at h
  rw [Category.assoc,← Functor.map_comp,Functor.map_comp] at h
  apply untwist_zero _ C.dual
  apply (cancel_epi ((Scheme.Modules.pullback I.subschemeι).map (clearUnit C).hom)).mp
  erw [Limits.comp_zero]
  exact h
end Presented
end

section
/-! Positive twists preserve a line extension and increase both degrees by the same amount -/
namespace Presented

def twisted (C : InvertibleSheaf X) :
    EPI.ExtRow (clearQuotient C B).obj (clearQuotient C N).obj where
  E := (clearLine C).obj R.E
  i := (clearLine C).map R.i
  p := (clearLine C).map R.p
  w := by rw [← Functor.map_comp,R.w,Functor.map_zero]
  short := R.short.map_of_exact (clearLine C)

variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]

theorem clear_deg (C N : InvertibleSheaf X) :
    (clearQuotient C N).eulerDegree K = N.eulerDegree K - C.eulerDegree K := by
  let _ : RelativeDimensionLE 1 (X ↘ Spec (.of K)) := relativeDimensionLE_of_smoothOfRelativeDimension 1 _
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  have e : (N.tensorProduct C.dual).obj ≅ (clearQuotient C N).obj := N.tensorProductObjIso C.dual
  rw [← InvertibleSheaf.eulerDegree_congr K e,InvertibleSheaf.eulerDegree_tensorProduct,
    InvertibleSheaf.eulerDegree_dual,sub_eq_add_neg]
end Presented
end

section
/-! Descending a nowhere vanishing section through the tensor equivalence -/
namespace Presented

theorem vector_onto (C : InvertibleSheaf X) (V : X.Modules)
    (g : 𝟙_ X.Modules ⟶ (clearLine C).obj V) :
    ∃ f : C.obj ⟶ V, asVector (D:=C) f = g := by
  obtain ⟨f,h⟩ := (clearLine C).map_surjective ((clearUnit C).inv ≫ g)
  exact ⟨f,by rw [asVector,h,Iso.hom_inv_id_assoc]⟩

theorem descend_section (C : InvertibleSheaf X) (q : V ⟶ W)
    (d : direction ((clearLine C).map q) I) (a : saturatedSections ((clearLine C).obj V)) :
    ∃ (f : C.obj ⟶ V) (L : InvertibleSheaf X), extendsTo f L.obj ∧
      (Scheme.Modules.pullback I.subschemeι).map (f ≫ q) = 0 := by
  obtain ⟨s,u,b⟩ := d
  obtain ⟨M,v,w,t⟩ := a s b
  obtain ⟨f,z⟩ := vector_onto C V (arrowOf _ s)
  let F := C.tensorRightDualEquivalence
  let L : InvertibleSheaf X := ⟨F.inverse.obj M.obj,by
    change TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
      (C.tensorRightDualEquivalence.inverse.obj M.obj)
    rw [C.tensorRightDualEquivalence_inverse]
    exact TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_tensorObj M.obj C.obj⟩
  refine ⟨f,L,descends (D:=C) f ?_,untwist_vector (C:=C) I f q ?_⟩
  · rw [z]
    exact change_quotient t (F.counitIso.app M.obj).symm
  · rw [z,pull_unit_iff]
    change I.subschemeι.pullbackSectionsLE _ ⊤ ⊤ I.subschemeι.preimage_top.ge
      (((clearLine C).map q).app ⊤ ((arrowOf _ s).app ⊤ (1 : Γ(X,⊤)))) = 0
    rw [value_arrow,← Scheme.Hom.pullbackSectionsLE_naturality]
    exact u
end Presented
end

section
/-! Effective numerical conditions for a prescribed negative subline -/
namespace Presented

variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (p : Spec (.of K) ⟶ X)

theorem negative [IsAlgClosed K] [Infinite K] (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (C : InvertibleSheaf X) (n : ℕ) (hn : n ≠ 0)
    (h : C.eulerDegree K + 4 ≤ B.eulerDegree K)
    (d : C.eulerDegree K + n + 2 ≤ N.eulerDegree K)
    (a : saturatedSections ((clearLine C).obj R.E)) :
    ∃ (f : C.obj ⟶ R.E) (L : InvertibleSheaf X), extendsTo f L.obj ∧
      (Scheme.Modules.pullback (p.ker^n).subschemeι).map (f ≫ R.p) = 0 := by
  refine descend_section (p.ker^n) C R.p ?_ a
  exact high_direction (B:=clearQuotient C B) (N:=clearQuotient C N)
    K (twisted (B:=B) (N:=N) R C) p hp g (by rw [clear_deg]; omega)
      n hn (by rw [clear_deg]; omega)
end Presented
end

section
/-! Determinants identify the quotient after changing the kernel line -/
namespace Presented

def cancel_line (C : InvertibleSheaf X)
    (e : C.obj ⊗ V ≅ C.obj ⊗ W) : V ≅ W := by
  have : (tensorRight C.obj).IsEquivalence := by
    rw [← C.tensorRightDualEquivalence_inverse]
    infer_instance
  exact (tensorRight C.obj).preimageIso ((β_ V C.obj) ≪≫ e ≪≫ (β_ C.obj W))

theorem quotient_of_det {D : InvertibleSheaf X} (e : B.obj ⊗ N.obj ≅ M.obj)
    (u : C.obj ⊗ D.obj ≅ M.obj)
    (f : C.obj ⟶ R.E) (L : InvertibleSheaf X) (y : extendsTo f L.obj) :
    extendsTo f D.obj := by
  obtain ⟨q,z,h⟩ := y
  exact change_quotient h (cancel_line C (wedgeIso (L:=C) (N:=L) h ≪≫
    (wedgeIso (L:=B) (N:=N) R.short).symm ≪≫ e ≪≫ u.symm))
end Presented
end

section
/-! A single bound on the kernel degree is sufficient at the ordinary end -/
namespace Presented

variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (p : Spec (.of K) ⟶ X)

theorem from_negative [IsAlgClosed K] [Infinite K] (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (e : B.obj ⊗ N.obj ≅ M.obj) (t : B.eulerDegree K ≤ -4)
    (U : LineExtension.Rows M) (r : finrank K (markedKernel K (p.ker^3) U.p) = 4)
    (a : saturatedSections ((clearLine B).obj U.E))
    (l : ∀ A : EPI.ExtRow B.obj N.obj, saturatedSections A.E)
    [R.E.IsQuasicoherent] {w : ℕ → ℕ} (k : Monotone w) (s : ∀ i, w (i+1) ≤ w i + 3)
    (L : InvertibleSheaf X) (m : ℕ) :
    ∃ S : LineExtension.Rows M, weightedDim K M p.ker L w m S ≤ count K R p.ker w m L.obj := by
  let O : InvertibleSheaf X := ⟨𝟙_ X.Modules,inferInstance⟩
  have o : O.eulerDegree K = 0 := by
    let _ : RelativeDimensionLE 1 (X ↘ Spec (.of K)) := relativeDimensionLE_of_smoothOfRelativeDimension 1 _
    let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
      Scheme.Modules.finite_cohomology_of_isProper K _ _
    let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
      Scheme.Modules.finite_cohomology_of_isProper K _ _
    have b : (O.tensorProduct M).eulerDegree K = M.eulerDegree K :=
      InvertibleSheaf.eulerDegree_congr K
        (O.tensorProductObjIso M ≪≫ (λ_ M.obj))
    rw [InvertibleSheaf.eulerDegree_tensorProduct] at b
    omega
  obtain ⟨f,T,v,u⟩ := negative (B:=O) (N:=M) K U p hp g B 3 (by decide)
    (by rw [o];omega) (by omega) a
  obtain ⟨q,z,h⟩ := quotient_of_det (B:=O) (N:=M) (M:=M) (C:=B) (D:=N)
    U (λ_ M.obj) e f T v
  let P : EPI.ExtRow B.obj N.obj := ⟨U.E,f,q,z,h⟩
  exact from_reflag (B:=B) (N:=N) (M:=M) K P p hp g d (by omega)
    U.short u r l R k s L m
end Presented
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
