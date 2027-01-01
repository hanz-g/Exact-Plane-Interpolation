import EPIPaperIActualOriginalGentleDegreeThreeCubicChart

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

/-- The open, two pullbacks, coefficient functions and polynomial, in order of quantification. -/
def LiteralCubicRead {D : Scheme.{u}} {R : Type u} [CommRing R]
    (U : D.Opens) (φ : D ⟶ Proj (MvPolynomial.homogeneousSubmodule (ULift.{u,0} (Fin 3)) R))
    (r : R →+* Γ(D,⊤)) : Prop :=
  let G := MvPolynomial.homogeneousSubmodule (ULift.{u,0} (Fin 3)) R
  let i₀ : ULift.{u,0} (Fin 3) := ULift.up (0 : Fin 3)
  let i₁ : ULift.{u,0} (Fin 3) := ULift.up (1 : Fin 3)
  let i₂ : ULift.{u,0} (Fin 3) := ULift.up (2 : Fin 3)
  let B := Proj.basicOpen G (MvPolynomial.X (R := R) i₀)
  ∃ hU : U ≤ φ ⁻¹ᵁ B,
    φ ⁻¹ᵁ B = U ∧
    let Xc : Γ(D,U) := φ.appLE B U hU (Proj.awayToSection G (MvPolynomial.X (R := R) i₀)
      (TauCeti.MvPolynomial.awayXRatio i₀ i₁))
    let Yc : Γ(D,U) := φ.appLE B U hU (Proj.awayToSection G (MvPolynomial.X (R := R) i₀)
      (TauCeti.MvPolynomial.awayXRatio i₀ i₂))
    ∃ c : Fin 6 → R, IsUnit (c 5) ∧
      let C : Fin 6 → Γ(D,U) := fun k : Fin 6 => D.presheaf.map U.leTop.op (r (c k))
      Yc^2 = C 0 + C 1 * Xc + C 2 * Yc + C 3 * Xc^2 + C 4 * (Xc*Yc) + C 5 * Xc^3

theorem literal_actual_original_gentle_degree_three_cubic_chart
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
                  LiteralCubicRead (M.obj.nonvanishingLocus z) φ
                    ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv ≫ p.appTop).hom := by
  intro D M j p
  obtain ⟨z,hz,hf,hI,hClass,O,hO,hk,x,hx,y,hy,hCover,hBase,hOpens,c,hunit,hU,hOpen,eq⟩ :=
    actual_original_gentle_degree_three_cubic_chart o m g hμ d N hi hs he data
  exact ⟨z,hz,hf,hI,hClass,O,hO,hk,x,hx,y,hy,hCover,hBase,hOpens,hU,hOpen,c,hunit,eq⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
