import EPIPaperIActualOriginalGentleCubicChartOnChosenMap
/-! On the SAME chosen original |3O| map the actual Z≠0 chart is the primitive section
complement, with the six labelled integral coefficients of the actual native section relation.
The actual origin, generators and marks are precisely those of the existing degree-three map.
This is a chart equation; no closed immersion of the whole semistable total is asserted. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped AlgebraicGeometry TensorProduct Matrix
open TopologicalSpace
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict Old)
open EPI.Incidence.Coble.RulingPoint (Diagram)
open EPI.Incidence.Coble.CurveEuler (curveMap)
open EPI.Incidence.Coble.Thickness (diskMap baseMap)
open EPI.ActualNormalConnecting (conormalBundle overClosed)
open EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry.Scheme.Modules
attribute [local instance] Hartogs.over overClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativePushforwardGlobalSectionsCokernel
open EPI.NativeConormalRatio
universe u
attribute [local instance 2100] Field.toCommRing
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {μ : Geometric K} {V : Cover T (μ • s)}
variable {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

attribute [local instance] CurveEuler.groundOver
open EPI.Incidence.Coble.SpecialUnion (oldIdeal gentleJoin special)
open EPI.Incidence.Coble.Thickness (SmoothingData)

open EPI.Incidence.Coble.OldNodes (star)

variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}

theorem actual_original_gentle_degree_three_cubic_chart
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2) :
    let D := gentleStrict V t
    let M := actualOriginalGentleConormalBundle a h
    let j := actualGentleCentralToTotal V t
    let p := baseMap D (diskMap V t)
    ∃ z : (Scheme.Modules.presheaf M.obj).obj (Opposite.op (⊤ : D.subscheme.Opens)),
      j.pullbackSections M.obj ⊤ z ≠ 0 ∧
      let I := M.zeroIdealSheaf z
      IsIso (I.subschemeι ≫ p) ∧
      ∃ hI : I.IsRelativeEffectiveCartier p,
        mk hI.isEffectiveCartier.toInvertibleSheaf = (mk M)⁻¹ ∧
        ∃ O : Spec (.of (PowerSeries K)) ⟶ D.subscheme,
          O ≫ p = 𝟙 _ ∧ O.ker = I ∧
          let P₂ := M.objTensorPow 2
          let P₃ := M.objTensorPow 3
          ∃ x : (Scheme.Modules.presheaf P₂.obj).obj (Opposite.op (⊤ : D.subscheme.Opens)),
            (I.comap j).subschemeι.pullbackSections ((Scheme.Modules.pullback j).obj P₂.obj) ⊤
              (j.pullbackSections P₂.obj ⊤ x) ≠ 0 ∧
            ∃ y : (Scheme.Modules.presheaf P₃.obj).obj (Opposite.op (⊤ : D.subscheme.Opens)),
              (I.comap j).subschemeι.pullbackSections ((Scheme.Modules.pullback j).obj P₃.obj) ⊤
                (j.pullbackSections P₃.obj ⊤ y) ≠ 0 ∧
              let s₀ : ULift.{u,0} (Fin 3) → Γ(P₃.obj,⊤) :=
                fun i => (![tensorPowSection z 3, tmulRight M.obj x z, y] : Fin 3 → Γ(P₃.obj,⊤)) i.down
              let G : ℕ → Submodule (PowerSeries K) (MvPolynomial (ULift.{u,0} (Fin 3)) (PowerSeries K)) :=
                MvPolynomial.homogeneousSubmodule (ULift.{u,0} (Fin 3)) (PowerSeries K)
              ∃ hCover : (⨆ i, P₃.obj.nonvanishingLocus (s₀ i)) = ⊤,
                let φ : D.subscheme ⟶ Proj G := P₃.projectiveMap (I := ULift.{u,0} (Fin 3)) (R := PowerSeries K)
                  s₀ ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv ≫ p.appTop).hom hCover
                φ ≫ Proj.toSpecCoeff G = p ∧
                  (∀ i : Fin 3, φ ⁻¹ᵁ Proj.basicOpen G (MvPolynomial.X (R := PowerSeries K) (ULift.up i)) =
                    P₃.obj.nonvanishingLocus (s₀ (ULift.up i))) ∧
                  ∃ c : Fin 6 → PowerSeries K, IsUnit (c 5) ∧
                    BaseCubicChart (M.obj.nonvanishingLocus z) φ
                      ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv ≫ p.appTop).hom c := by
  intro D M j p
  obtain ⟨z,hz,hf,hI,hClass,O,hO,hk,x,hx,y,hy,hCover,hBase,hOpens⟩ :=
    actual_original_gentle_degree_three_projective_map o m g hμ d N hi hs he data
  refine ⟨z,hz,hf,hI,hClass,O,hO,hk,x,hx,y,hy,hCover,hBase,hOpens,?_⟩
  obtain ⟨c,hunit,_,hchart⟩ :=
    actual_original_gentle_cubic_chart_on_chosen_map
      o m g hμ d N hi hs he data z hz hf hI O hO hk x hx y hy hCover
  exact ⟨c,hunit,hchart⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
