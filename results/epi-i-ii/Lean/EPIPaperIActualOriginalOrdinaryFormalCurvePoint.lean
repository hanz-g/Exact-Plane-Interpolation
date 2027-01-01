import EPIPaperICommonGermFormalPoint
import EPIPaperICommonLiftUnmarkedProjection

/-! The ordinary point in the original moving-zero proof is not the
crossing P. Its prescribed faithful formal plane arc is lifted to the
actual strict curve, preserving the exact plane parameter and ground field.
No new plane arc or curve marking is chosen. -/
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
variable {K S : Type u} [Field K] [Field S] [Algebra K S] [Infinite K]
variable {v : Ten → K × K} {f : Bin K} {A : Div}
variable {ρ : Coord f →ₐ[K] PowerSeries S} {Q : Fin 2 → K}
open BlowBase (coordsOf)
open ProjCoordinates
variable {C : Realized K (strict v A)} [IsReduced C.ideal.subscheme]

theorem actual_original_ordinary_formal_curve_point
    (i : Function.Injective v) (avoids : ∀ k, Q ≠ markCoordinate (v k))
    (h : AtPoint ρ Q) (inj : Function.Injective ρ)
    (b : Actual v A f) (r : C.ideal = FiberEquation.curve v A.1.toNat f) :
    ∃ g : SpecOf (PowerSeries S) ⟶ C.ideal.subscheme,
      g ≫ C.ideal.subschemeι ≫ down (coordsOf v) = plane ρ ∧
      IsSchemeTheoreticallyDominant g ∧
      g ≫ (C.ideal.subscheme ↘ Spec (.of K)) =
        Spec.map (CommRingCat.ofHom (algebraMap K (PowerSeries S))) ∧
      centre S ≫ (g ≫ C.ideal.subschemeι ≫ down (coordsOf v)) =
        Spec.map (CommRingCat.ofHom (algebraMap K S)) ≫ markedPoint Q := by
  have ha : Set.range (plane ρ) ⊆ Set.range (outside (coordsOf v)).ι := by
    apply in_open
    rw [plane_special h]
    rintro _ ⟨x,rfl⟩
    refine ⟨⟨_,?_⟩,rfl⟩
    exact Lift.away_at avoids i
      ((Spec.map (CommRingCat.ofHom (algebraMap K S))) x)
  let l := IsOpenImmersion.lift (outside (coordsOf v)).ι (plane ρ) ha
  have hl : l ≫ (outside (coordsOf v)).ι = plane ρ :=
    IsOpenImmersion.lift_fac _ _ _
  let u := l ≫ plain (coordsOf v)
  have he : u.ker = FiberEquation.curve v f.totalDegree f := by
    have := plane_noetherian K
    change (l ≫ plain (coordsOf v)).ker = FiberEquation.curve v f.totalDegree f
    rw [Scheme.Hom.ker_comp,FiberEquation.curve,from_unmarked,Scheme.Hom.ker_comp,
      ker_fst_of_isClosedImmersion,ker_subschemeι,← plane_image inj b.nz,← hl,
      Scheme.Hom.ker_comp,comap_map_of_flat_of_mono]
  have hu : u.ker = C.ideal := by
    rw [he,r,← b.degree,Int.toNat_natCast]
  have c : QuasiCompact u := by
    have := BlowCenter.noetherian (coordsOf v)
    infer_instance
  obtain ⟨g,hg,hd⟩ := @reads_all _ _ C.ideal u c hu _
  have hDown : g ≫ C.ideal.subschemeι ≫ down (coordsOf v) = plane ρ := by
    let d : Surface (Hartogs.coordinates v) ⟶ ProjectiveMarks.Plane K := down (coordsOf v)
    have hg' : g ≫ C.ideal.subschemeι = u := hg
    calc
      g ≫ C.ideal.subschemeι ≫ d = (g ≫ C.ideal.subschemeι) ≫ d :=
        (Category.assoc g C.ideal.subschemeι d).symm
      _ = u ≫ d := congrArg
        (fun a : SpecOf (PowerSeries S) ⟶ Surface (Hartogs.coordinates v) => a ≫ d) hg'
      _ = l ≫ (plain (coordsOf v) ≫ down (coordsOf v)) :=
        Category.assoc l (plain (coordsOf v)) (down (coordsOf v))
      _ = l ≫ (outside (coordsOf v)).ι := by rw [plain_down]
      _ = plane ρ := hl
  have hPlaneBase : plane ρ ≫ ProjectiveMarks.base K =
      Spec.map (CommRingCat.ofHom (algebraMap K (PowerSeries S))) := by
    rw [plane,front,ProjectiveMarks.base,Category.assoc,
      inclusion_base,Copies.projection,← Spec.map_comp,← CommRingCat.ofHom_comp]
    have e : (ρ.toRingHom.comp (res f).toRingHom).comp (algebraMap K (Bin K)) =
        algebraMap K (PowerSeries S) := RingHom.ext (fun x => by
      change ρ (res f (algebraMap K (Bin K) x)) = _
      rw [AlgHom.commutes,AlgHom.commutes])
    rw [e]
  refine ⟨g,hDown,hd,?_,?_⟩
  · change g ≫ C.ideal.subschemeι ≫ (down (coordsOf v) ≫ ProjectiveMarks.base K) = _
    have q : g ≫ C.ideal.subschemeι ≫ (down (coordsOf v) ≫ ProjectiveMarks.base K) =
        (g ≫ C.ideal.subschemeι ≫ down (coordsOf v)) ≫ ProjectiveMarks.base K := by
      let d : Surface (Hartogs.coordinates v) ⟶ ProjectiveMarks.Plane K := down (coordsOf v)
      exact (congrArg (fun a : C.ideal.subscheme ⟶ Spec (.of K) => g ≫ a)
           (Category.assoc C.ideal.subschemeι d (ProjectiveMarks.base K)).symm).trans
          (Category.assoc g (C.ideal.subschemeι ≫ d) (ProjectiveMarks.base K)).symm
    exact q.trans ((congrArg
      (fun m : SpecOf (PowerSeries S) ⟶ ProjectiveMarks.Plane K =>
        m ≫ ProjectiveMarks.base K) hDown).trans hPlaneBase)
  · exact (congrArg (fun a : SpecOf (PowerSeries S) ⟶ ProjectiveMarks.Plane K =>
      centre S ≫ a) hDown).trans (plane_special h)

end
end EPI.Incidence.Coble.TwoWeights.Branch
