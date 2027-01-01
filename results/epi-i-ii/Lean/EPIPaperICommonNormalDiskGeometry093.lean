import EPIMarkedDirection
import EPIPaperICommonNormalDiskBase093
import EPIDirectionConormal

/-! Paper I, Section 2. The complete flat marked blow-up, the Cartesian squares and the conormal
on the same strict transform. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open TangentBase Transverse EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open Scheme.IdealSheafData
open PlaneBase BlowBase BlowCenter
open EPI.ExtRow EPI.ExtRow.Thickening
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix EPI.PolynomialJet
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

section
/-! Choose simultaneous slices together with their actual Cartesian special fibres. -/
variable {R : Type u} [CommRing R] (F : TangentBase.Family v R)
  (A : Reduction F.b F.σ v) (w : Motion K)

/-- Keep the Cartesian square that is lost when only the row is recorded. -/
theorem slice_square :
    ∃ P : TangentBase.Slice F A w, IsPullback P.model.j
      (BlowCenter.family (coordinates v)) (BlowCenter.family (TangentBase.first v w))
        (ofRing (Transverse.residue K)) := by
  obtain ⟨d,f,m,q,_⟩ := BlowBase.fiber (F.eval w) F.sep (F.atVector w)
  obtain ⟨j,c,z,h⟩ := triangle (F.eval w) (Transverse.residue K) (F.onCentre w) A.square A.plane q
  have hb : Flat (BlowCenter.family (TangentBase.first v w)) := RadialChart.flat_surface d
  obtain ⟨a,t,r⟩ := dual_model (K:=K) (i:=j) (p:=BlowCenter.family (coordinates v))
    (f:=BlowCenter.family (TangentBase.first v w)) h
  exact ⟨⟨⟨f,j,c,a,t,r⟩,q.w,z,m.w,h.w⟩,h⟩
end

section
/-! One flat marked blow-up over the complete disk with its first, special and generic fibres. -/
variable (v) (w : Motion K)

/-- The actual moving marked blow-up over the full power series ring.
The square over the plane remembers the blowdown; the generic fibre
uses the very same straight-line coordinates. -/
structure Straight (k : Surface (TangentBase.first v w) ⟶ Surface (diskMarks v w)) : Prop where
  flat : Flat (BlowCenter.family (diskMarks v w))
  sq : IsPullback k (BlowCenter.family (TangentBase.first v w))
    (BlowCenter.family (diskMarks v w)) (firstTime K)
  plane : IsPullback (down (TangentBase.first v w)) k (planeMap (twoDigits K)) (down (diskMarks v w))
  marked : (BlowCenter.exceptional (diskMarks v w)).comap k =
    BlowCenter.exceptional (TangentBase.first v w)
  generic : ∀ {L : Type u} [Field L] (σ : PowerSeries K →+* L),
    BlowBase.Fiber (diskMarks v w) σ (coordinates (linearArc σ v w))

theorem straight (d : Function.Injective v) : ∃ k, Straight v w k := by
  have s := arc_separated v w d
  obtain ⟨_,k,sq,q,z⟩ := BlowBase.fiber (twoDigits K) s (arc_first v w)
  exact ⟨k,RadialChart.flat_surface s,sq,q,z,fun {_} _ σ =>
    BlowBase.fiber σ s (arc_generic v w σ)⟩

variable {v w} {k : Surface (TangentBase.first v w) ⟶ Surface (diskMarks v w)}
    {j : Surface (coordinates v) ⟶ Surface (TangentBase.first v w)}

theorem central_square (a : Straight v w k)
    (t : IsPullback j (BlowCenter.family (coordinates v)) (BlowCenter.family (TangentBase.first v w))
        (ofRing (Transverse.residue K))) :
    IsPullback (j ≫ k) (BlowCenter.family (coordinates v))
      (BlowCenter.family (diskMarks v w)) (zeroTime K) := by
  rw [← first_origin]
  exact t.paste_horiz a.sq
end

section
/-! Canonical comparison of the conormal of the actual marked divisor in the whole and truncated families. -/
open Copies (SpecOf)
variable {E F B : Scheme.{u}} [E.Over (Spec (.of K))] {L : E.Modules}
  (M : Realized K L) (j : E ⟶ F) [IsClosedImmersion j] (k : F ⟶ B)
  (u₁ : F ⟶ SpecOf (D K)) (p : B ⟶ SpecOf (PowerSeries K))
  (sq : IsPullback k u₁ p (firstTime K))
  (z : E ⟶ SpecOf K) (h : j ≫ u₁ = z ≫ ofRing (Transverse.residue K))

def fullComparison : M.inFamily (j ≫ k) ≅ M.inFamily j := by
  have h₀ : M.through j ≫ u₁ = (M.ideal.subschemeι ≫ z) ≫ ofRing (Transverse.residue K) := by
    rw [Realized.through,Category.assoc,h,Category.assoc]
  let u := fun i : M.ideal.subscheme ⟶ B => LineExtension.conormalAlong i.ker i
  exact eqToIso (congrArg u (Category.assoc M.ideal.subschemeι j k).symm) ≪≫
    disk_conormal (M.through j) k u₁ p sq (M.ideal.subschemeι ≫ z) h₀
end

end
end EPI.Incidence.Coble.NormalPencil
