import EPIPaperICommonIndependentJetOpen093

/-! I, Lemma 6.2. The actual rank-one summands on 3P and their projected kernels on the fixed curve. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open Module Filter

section
/-! Projections in the actual splitting on the marked scheme. -/
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)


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
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] globalSectionsBaseModule
variable {B : Type u} [AddCommGroup B] [Module K B]
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)
open TauCeti.AlgebraicGeometry.Scheme.Modules
variable {σ : Type}
open AffineParameters
namespace IndependentJet
variable {S : Type u} [CommRing S] (Z : ShortComplex (ModuleCat.{u} S)) (h : Z.Splitting)

/-- A split row of modules identifies its middle term with a product.
The second projection is the given quotient, without changing its target. -/
def product : Z.X₂ ≃ₗ[S] Z.X₁ × Z.X₃ :=
  (h.isoBinaryBiproduct ≪≫ ModuleCat.biprodIsoProd Z.X₁ Z.X₃).toLinearEquiv

theorem product_snd (v : Z.X₂) : (product Z h v).2 = Z.g v := by
  change ((ModuleCat.biprodIsoProd _ _).hom (h.isoBinaryBiproduct.hom v)).2 = _
  rw [ModuleCat.biprodIsoProd_hom_apply]
  change (biprod.snd : Z.X₁ ⊞ Z.X₃ ⟶ Z.X₃) (h.isoBinaryBiproduct.hom v) = _
  rw [← ConcreteCategory.comp_apply]
  simp

theorem product_f (v : Z.X₁) : product Z h (Z.f v) = (v,0) := by
  apply Prod.ext
  · change ((ModuleCat.biprodIsoProd _ _).hom (h.isoBinaryBiproduct.hom (Z.f v))).1 = _
    rw [ModuleCat.biprodIsoProd_hom_apply]
    change (biprod.fst : Z.X₁ ⊞ Z.X₃ ⟶ Z.X₁) (h.isoBinaryBiproduct.hom (Z.f v)) = v
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply]
    simp
  · rw [product_snd,← ConcreteCategory.comp_apply,Z.zero]
    rfl
end IndependentJet
end

section
/-! Frames over an entire infinitesimal neighbourhood, with the actual quotient. -/
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)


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
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] globalSectionsBaseModule
variable {B : Type u} [AddCommGroup B] [Module K B]
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)
open TauCeti.AlgebraicGeometry.Scheme.Modules
variable {σ : Type}
open AffineParameters
namespace IndependentJet

/-- A frame on the whole marked subscheme. The last coordinate is the
original quotient, the first fixes a generator of the original direction. -/
structure Frame (I : X.IdealSheafData) (M : InvertibleSheaf X)
    (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj) where
  pair : jetTarget I R.E ≃ₗ[Γ(I.subscheme,⊤)] Γ(I.subscheme,⊤) × jetTarget I M.obj
  last : ∀ v, (pair v).2 =
    Scheme.Modules.Hom.app ((Scheme.Modules.pullback I.subschemeι).map R.p) ⊤ v
  first : ∃ e : Γ(I.subscheme,⊤) ≃ₗ[Γ(I.subscheme,⊤)]
      jetTarget I (SheafOfModules.unit X.ringCatSheaf), ∀ c,
    pair (Scheme.Modules.Hom.app ((Scheme.Modules.pullback I.subschemeι).map R.i) ⊤ (e c)) = (c,0)
  line : Nonempty (Γ(I.subscheme,⊤) ≃ₗ[Γ(I.subscheme,⊤)] jetTarget I M.obj)

theorem frame_exists [IsProper (X ↘ Spec (.of K))]
    (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _) (n : ℕ) (hn : n ≠ 0) :
    Nonempty (Frame (o.ker^n) M R) := by
  let J := o.ker^n
  let j := J.subschemeι
  let _ : IsClosedImmersion o := o.isClosedImmersion_of_comp_eq_id h
  let S : ShortComplex X.Modules := R.sc
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₁ :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_unit X
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃ := M.property
  obtain ⟨⟨spl⟩,⟨e₁⟩,⟨e₃⟩⟩ :=
    EPI.NativeSpatialPointLineExtension.actual_native_spatial_point_power_line_extension_split
      K o n hn S R.short
  let F := Scheme.Modules.pullback j
  let _ : F.PreservesZeroMorphisms :=
    inferInstanceAs ((Scheme.Modules.pullback j).PreservesZeroMorphisms)
  let P := S.map F
  let G := sectionsFunctor (⊤ : J.subscheme.Opens)
  let Z := P.map G
  let H : Z.Splitting := spl.map G
  let e : Γ(J.subscheme,⊤) ≃ₗ[Γ(J.subscheme,⊤)] Γ(P.X₁,⊤) :=
    (G.mapIso e₁).toLinearEquiv
  let a := (product Z H).trans (LinearEquiv.prodCongr e.symm (LinearEquiv.refl _ _))
  refine ⟨a,fun v => product_snd Z H v,⟨e,?_⟩,⟨(G.mapIso e₃).toLinearEquiv⟩⟩
  intro c
  change LinearEquiv.prodCongr e.symm (LinearEquiv.refl _ _) (product Z H (Z.f (e c))) = (c,0)
  exact (congrArg (LinearEquiv.prodCongr e.symm (LinearEquiv.refl _ _))
    (product_f Z H (e c))).trans (Prod.ext (e.symm_apply_apply c) rfl)
end IndependentJet
end

section
/-! The independent ratio chart consists of direct summands on the full thickening. -/
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)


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
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] globalSectionsBaseModule
variable {B : Type u} [AddCommGroup B] [Module K B]
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)
open TauCeti.AlgebraicGeometry.Scheme.Modules
variable {σ : Type}
open AffineParameters
namespace IndependentJet
namespace Frame
variable {I R} (F : Frame I M R)

/-- Projection along the graph, with the original line as quotient. -/
def quotient (m : jetTarget I M.obj) :
    jetTarget I R.E →ₗ[Γ(I.subscheme,⊤)] jetTarget I M.obj :=
  let π₁ := LinearMap.fst Γ(I.subscheme,⊤) Γ(I.subscheme,⊤) (jetTarget I M.obj)
  let π₂ := LinearMap.snd Γ(I.subscheme,⊤) Γ(I.subscheme,⊤) (jetTarget I M.obj)
  (π₂ - π₁.smulRight m).comp F.pair.toLinearMap

theorem project (m : jetTarget I M.obj) (v : jetTarget I R.E) :
    F.quotient m v = (F.pair v).2 - (F.pair v).1 • m := rfl

def graph (m : jetTarget I M.obj) :
    Γ(I.subscheme,⊤) →ₗ[Γ(I.subscheme,⊤)] jetTarget I R.E :=
  let e := LinearMap.id (R:=Γ(I.subscheme,⊤)) (M:=Γ(I.subscheme,⊤))
  F.pair.symm.toLinearMap.comp (e.prod (e.smulRight m))

theorem read_graph (m : jetTarget I M.obj) (a : Γ(I.subscheme,⊤)) :
    F.pair (F.graph m a) = (a,a • m) :=
  F.pair.apply_symm_apply _

/-- Every graph defines a free rank-one summand, with the literal
quotient and a section of the projection over the whole Artin ring. -/
theorem direct (m : jetTarget I M.obj) :
    Function.Injective (F.graph m) ∧
    LinearMap.ker (F.quotient m) = LinearMap.range (F.graph m) ∧
    ∃ j : jetTarget I M.obj →ₗ[Γ(I.subscheme,⊤)] jetTarget I R.E,
      Function.LeftInverse (F.quotient m) j := by
  refine ⟨?_,?_,?_⟩
  · intro x y e
    have h := congrArg F.pair e
    rw [read_graph,read_graph] at h
    exact congrArg Prod.fst h
  · ext x
    rw [LinearMap.mem_ker,project,sub_eq_zero,LinearMap.mem_range]
    constructor
    · intro h
      refine ⟨(F.pair x).1,F.pair.injective ?_⟩
      rw [read_graph]
      exact Prod.ext rfl h.symm
    · rintro ⟨a,rfl⟩
      rw [read_graph]
  · refine ⟨F.pair.symm.toLinearMap.comp (LinearMap.inr _ _ _),?_⟩
    intro y
    rw [project]
    change (F.pair (F.pair.symm (0,y))).2 - (F.pair (F.pair.symm (0,y))).1 • m = y
    rw [F.pair.apply_symm_apply]
    exact (congrArg (y - ·) (zero_smul Γ(I.subscheme,⊤) m)).trans (sub_zero y)
end Frame
end IndependentJet
end

section
/-! Projected jets on the actual curve, with independent direction. -/
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)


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
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] globalSectionsBaseModule
variable {B : Type u} [AddCommGroup B] [Module K B]
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)
open TauCeti.AlgebraicGeometry.Scheme.Modules
variable {σ : Type}
open AffineParameters
namespace IndependentJet
namespace Frame
variable {I R} (F : Frame I M R)
variable [I.subscheme.Over (Spec (.of K))] [I.subschemeι.IsOver (Spec (.of K))]
attribute [local instance] rowSections

/-- The restriction of an actual global section followed by projection
along the indicated direction. No choice of direction away from I
occurs in this map. -/
def jet (K : Type u) [Field K] [X.Over (Spec (.of K))]
    [I.subscheme.Over (Spec (.of K))] [I.subschemeι.IsOver (Spec (.of K))]
    (m : jetTarget I M.obj) : Γ(R.E,⊤) →ₗ[K] jetTarget I M.obj :=
  let L : jetTarget I R.E →ₗ[K] jetTarget I M.obj :=
    { toFun := F.quotient m
      map_add' := map_add _
      map_smul' := fun c x => (F.quotient m).map_smul (baseRingToGlobalSections K I.subscheme c) x }
  L.comp (restrictSections (K:=K) I.subschemeι R.E)

theorem jet_eq (m : jetTarget I M.obj) (s : Γ(R.E,⊤)) :
    F.jet K m s =
      let v := F.pair (I.subschemeι.pullbackSectionsLE R.E ⊤ ⊤ I.subschemeι.preimage_top.ge s)
      v.2 - v.1 • m := rfl

theorem mem (m : jetTarget I M.obj) (s : Γ(R.E,⊤)) :
    s ∈ LinearMap.ker (F.jet K m) ↔
      ∃ a : Γ(I.subscheme,⊤), F.graph m a =
        I.subschemeι.pullbackSectionsLE R.E ⊤ ⊤ I.subschemeι.preimage_top.ge s := by
  change I.subschemeι.pullbackSectionsLE R.E ⊤ ⊤ I.subschemeι.preimage_top.ge s ∈
    LinearMap.ker (F.quotient m) ↔ _
  rw [(F.direct m).2.1]
  exact Iff.rfl

theorem central :
    LinearMap.ker (F.jet K 0) = markedKernel K I R.p := by
  ext s
  refine Iff.trans ?_ (marked_mem (K:=K) I R.p s).symm
  rw [LinearMap.mem_ker,jet_eq]
  dsimp only
  erw [smul_zero,sub_zero,F.last]
end Frame
end IndependentJet
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
