import EPIPaperICommonGermFromPlane

/-! The transverse polynomial itself gives the formal parameter on the strict transform. -/
namespace EPI.Incidence.Coble.TwoWeights.Branch
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K S : Type u} [Field K] [Field S] [Algebra K S]
variable {v : Ten → K × K} {f s : Bin K} {P : Fin 2 → K} {A B D : Div}
variable {ρ : Coord s →ₐ[K] PowerSeries S}

open BlowBase (coordsOf)
variable {C : Realized K (strict v A)} {G : Realized K (strict v B)}
variable (i : Function.Injective v) (p : MarkedMeet.Single v A B f s P)


include i p in
theorem uniform_branch [IsAlgClosed K] [Infinite K]
    (a : Actual v A f) (b : Actual v B s) (ps : Prime s)
    (u : C.ideal = FiberEquation.curve v A.1.toNat f)
    (r : G.ideal = FiberEquation.curve v B.1.toNat s) [IsReduced G.ideal.subscheme] :
    ∃ T : AtTrace (K:=K) (BinaryFrame.traceIdeal G C.ideal) K, T.HasParameter := by
  obtain ⟨ρ,h,k,l⟩ := parameterized_branch ps p.cross (x:=PowerSeries.X (R:=K))
    PowerSeries.constantCoeff_X PowerSeries.X_ne_zero
  obtain ⟨g,e,d⟩ := on_curve i p h b (injective l) r
  have q : g ≫ (G.ideal.subscheme ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K (PowerSeries K))) := by
    change g ≫ G.ideal.subschemeι ≫ _ = _
    rw [← Category.assoc,e]
    exact surface_base i p h
  let T : AtTrace (K:=K) (BinaryFrame.traceIdeal G C.ideal) K :=
    ⟨g,q,d,through_other i p h a b u e⟩
  refine ⟨T,T.from_plane (G.ideal.subschemeι ≫ down (coordsOf v))
    (ρ.toRingHom.comp (res s).toRingHom) ?_ (f:=f) k⟩
  change g ≫ G.ideal.subschemeι ≫ down (coordsOf v) = plane ρ
  exact (Category.assoc g G.ideal.subschemeι (down (coordsOf v))).symm.trans
    ((congrArg (fun z => z ≫ down (coordsOf v)) e).trans
      ((Category.assoc (liftPlain i p h) (plain (coordsOf v)) (down (coordsOf v))).trans
        ((congrArg (fun z => liftPlain i p h ≫ z) (plain_down (coordsOf v))).trans
          (lift_plain i p h))))

end
end EPI.Incidence.Coble.TwoWeights.Branch
