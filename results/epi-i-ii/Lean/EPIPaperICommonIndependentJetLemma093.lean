import EPIPaperICommonIndependentJetFrame093
import EPIPaperICommonFastRankZariski093

/-! I, Lemma 6.2. For every degree-nine determinant, choose Q, an extension and a direction independently on successive dense open sets. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open Module Filter

section
/-! From a pointed polynomial test to a dense open subset of the affine chart. -/
variable {K : Type u} [Field K]
  {A B C U D : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup U] [AddCommGroup D] [Module K A] [Module K B] [Module K C]
  [Module K U] [Module K D] {σ : Type}
open AffineParameters
namespace IndependentJet

/-- Affine functionals on the direction chart are regular in every
choice of coordinates. -/
theorem affine [Fintype σ] (a : K) (l : (σ → K) →ₗ[K] K) :
    scalar fun t => a - l t := by
  classical
  let e := Pi.basisFun K σ
  refine ⟨MvPolynomial.C a - ∑ i : σ, MvPolynomial.X i * MvPolynomial.C (l (e i)),fun t => ?_⟩
  rw [map_sub,MvPolynomial.eval_C,map_sum]
  apply congrArg (a - ·)
  have r : ∑ i : σ, t i • e i = t := by
    simpa only [e,Pi.basisFun_repr] using e.sum_repr t
  calc
    _ = ∑ i : σ, l (t i • e i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,map_smul,smul_eq_mul]
    _ = l t := by rw [← map_sum,r]

/-- A specified nonempty Zariski open set containing the initial direction. -/
theorem dense_neighbourhood [Infinite K]
    (a : σ → K) (T : (σ → K) → Prop) (e : ∀ᶠ t in around a, T t) :
    let _ := AffineParameters.zariski (K:=K) (σ:=σ)
    ∃ Z : Set (σ → K), IsOpen Z ∧ a ∈ Z ∧ Dense Z ∧ ∀ t ∈ Z, T t := by
  let _ := AffineParameters.zariski (K:=K) (σ:=σ)
  have h : {t | T t} ∈ nhds a := by rw [AffineParameters.neighbourhood]; exact e
  obtain ⟨Z,l,g,p⟩ := mem_nhds_iff.mp h
  exact ⟨Z,g,p,AffineParameters.dense g ⟨a,p⟩,fun _ ht => l ht⟩
end IndependentJet
end

section
/-! Affine variation in all three independent direction coordinates. -/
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

/-- An arbitrary linear choice of the three coordinates. Each matrix
entry of the projected jet varies affinely, even for nonreduced I. -/
theorem family_jet [Fintype σ]
    (E : (σ → K) →ₗ[K] jetTarget I M.obj) :
    AffineParameters.family (fun t => F.jet K (E t)) := by
  intro s l
  let v := F.pair (I.subschemeι.pullbackSectionsLE R.E ⊤ ⊤ I.subschemeι.preimage_top.ge s)
  let m : jetTarget I M.obj →ₗ[K] jetTarget I M.obj :=
    { toFun := (v.1 • ·)
      map_add' := smul_add _
      map_smul' := by
        intro c x
        change v.1 • (baseRingToGlobalSections K I.subscheme c • x) =
          baseRingToGlobalSections K I.subscheme c • (v.1 • x)
        exact smul_comm _ _ _ }
  have e (t : σ → K) : l (F.jet K (E t) s) =
      l v.2 - (l.comp (m.comp E)) t := map_sub l v.2 (m (E t))
  simp only [e]
  exact affine _ _
end Frame
end IndependentJet
end

section
/-! The three-dimensional affine ratio chart over the actual point power. -/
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
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
namespace IndependentJet
variable (p : Spec (.of K) ⟶ X)

/-- Coordinates on the direction chart over the spatial infinitesimal
neighbourhood, using the length of the actual marked ideal. -/
theorem three (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (F : Frame (p.ker^3) M R) :
    let I := p.ker^3
    let _ : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ (X ↘ Spec (.of K))⟩
    finrank K (jetTarget I M.obj) = 3 ∧ Nonempty ((Fin 3 → K) ≃ₗ[K] jetTarget I M.obj) := by
  let J := p.ker^3
  let f := X ↘ Spec (.of K)
  let _ : J.subscheme.Over (Spec (.of K)) := ⟨J.subschemeι ≫ f⟩
  let _ : IsClosedImmersion p := p.isClosedImmersion_of_comp_eq_id hp
  let _ : Algebra K Γ(J.subscheme,⊤) := (baseRingToGlobalSections K J.subscheme).toAlgebra
  have len : J.IsEffectiveCartier ∧ IsFinite (J.subschemeι ≫ f) ∧
      Module.Finite K Γ(J.subscheme,⊤) ∧ finrank K Γ(J.subscheme,⊤) = 3 :=
    EPI.NativeSpatialMarkedCurveLength.actual_native_smooth_curve_rational_section_spatial_length
      K f p hp 3
  obtain ⟨e⟩ := F.line
  let a : Γ(J.subscheme,⊤) ≃ₗ[K] jetTarget J M.obj :=
    { toEquiv := e.toEquiv
      map_add' := e.map_add
      map_smul' := by
        intro c x
        change e (baseRingToGlobalSections K J.subscheme c • x) =
          baseRingToGlobalSections K J.subscheme c • e x
        exact e.map_smul _ _ }
  have n := a.finrank_eq.symm.trans len.2.2.2
  let _ : FiniteDimensional K (jetTarget J M.obj) := .of_finrank_eq_succ n
  exact ⟨n,⟨(Module.finBasisOfFinrankEq K (jetTarget J M.obj) n).equivFun.symm⟩⟩
end IndependentJet
end

section
/-! All compatible frames and all coordinates on the independent direction chart. -/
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
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
namespace IndependentJet
variable (p : Spec (.of K) ⟶ X)
attribute [local instance 2100] AffineParameters.zariski
attribute [local instance] rowSections

/-- Independent choice of a direction after fixing the middle bundle.
Every compatible frame and every choice of linear coordinates on the
ratio chart work. The good open contains the original direction. -/
def Directions (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (M : InvertibleSheaf X) (I J : X.IdealSheafData)
    (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj) : Prop :=
  let _ : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ (X ↘ Spec (.of K))⟩
  let _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  Nonempty (Frame I M R) ∧ Nonempty ((Fin 3 → K) ≃ₗ[K] jetTarget I M.obj) ∧
    ∀ (F : Frame I M R) (E : (Fin 3 → K) ≃ₗ[K] jetTarget I M.obj),
      ∃ Z : Set (Fin 3 → K), IsOpen Z ∧ 0 ∈ Z ∧ Dense Z ∧
        ∀ t ∈ Z, Tests (V:=R.E) J (LinearMap.ker (F.jet K (E t)))

theorem directions [IsAlgClosed K] [Infinite K]
    (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (m : MovingRow K M (p.ker^3) o R) :
    Directions K M (p.ker^3) o.ker R := by
  let I := p.ker^3
  let _ : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ (X ↘ Spec (.of K))⟩
  let _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  obtain ⟨r⟩ := frame_exists (M:=M) R p hp 3 (by decide)
  obtain ⟨c,v⟩ := three (M:=M) R p hp r
  refine ⟨⟨r⟩,v,?_⟩
  intro F E
  apply dense_neighbourhood
  have e : LinearMap.ker (F.jet K (E 0)) = markedKernel K I R.p := by
    rw [map_zero]
    exact F.central
  exact near (M:=M) R I o h u d m c (fun t => F.jet K (E t))
    (F.family_jet E.toLinearMap) 0 e
end IndependentJet
end

section
/-! Paper I, Lemma 6.2 with all three successive open choices. -/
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
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
namespace IndependentJet
variable (p : Spec (.of K) ⟶ X)
open EPI.Incidence.Coble.TwoWeights.Applications

/-- Lemma 6.2 for any degree-nine determinant on a smooth proper
genus-two curve. First choose Q on the curve, then the extension class.
The last choice is an independent direction on the fixed bundle over
3P, in any compatible frame and for every representative of the class. -/
theorem lemma_6_2 [IsAlgClosed K] [CharZero K]
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9) :
    onCurveOpen K fun q => q (closedPoint K) ∉ p.ker.support ∧
      GeneralRows K M (fun R => MovingRow K M (p.ker^3) q R ∧
        Directions K M (p.ker^3) q.ker R) := by
  apply (extension_open (M:=M) p hp g d).transfer
  rintro q h ⟨n,t⟩
  exact ⟨n,(generally_moving t).mono fun S y =>
    ⟨y,directions (M:=M) S q p h hp g d y⟩⟩
end IndependentJet
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
