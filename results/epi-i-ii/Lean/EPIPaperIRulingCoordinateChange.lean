import EPIPaperIRulingActualBridges

/-! The moving and special radial coordinates agree on their common parameter open. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.ExceptionalWeight
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.RadialChart hiding principal
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Smoothing

open EPI.Incidence.Coble.SeamAffine
variable {Y : Scheme.{u}} {F : Expansion K 11} {E : Expansion K 1}
variable {p : Y ⟶ BlowCenter.Surface W} {q : Y ⟶ SpecOf (Polys (PowerSeries K))}


open EPI.Incidence.Coble.ModifiedCentre (Presentation swiftStrict gentleStrict)
open EPI.Incidence.Coble.SpecialUnion (oldIdeal swiftBridge gentleBridge)
open EPI.Incidence.Coble.SplitSections (excluded omitted)
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
variable [CharZero K] [IsAlgClosed K]

open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.Incidence.Coble.CenterMeet (residue)
variable {j : Ten} {z : Fin 2 → K} {i : Fin 2}

section
omit [CharZero K] [IsAlgClosed K]

theorem radial_map (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (j : Ten) (i : Fin 2) :
    (MvPolynomial.map PowerSeries.constantCoeff).comp (radial (W j) i) =
      (radial (specialList e j) i).comp (MvPolynomial.map PowerSeries.constantCoeff) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,radial_C,MvPolynomial.map_C,RingHom.comp_apply,MvPolynomial.map_C,radial_C]
  intro k
  have l : PowerSeries.constantCoeff (W j k) = specialList e j k := congrFun (congrFun h.marks j) k
  simp only [RingHom.comp_apply,radial_X,MvPolynomial.map_X,map_add,map_mul,MvPolynomial.map_C,l,
    PlaneBlowup.ray]
  split <;> simp

theorem radial_closed (w : Fin 2 → PowerSeries K) (i : Fin 2) (g : z 0 = 0) :
    (residue z).comp (radial w i) = PowerSeries.constantCoeff.comp (MvPolynomial.eval w) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,radial_C,CenterMeet.residue,RingHom.comp_apply,MvPolynomial.map_C,
      MvPolynomial.eval_C,RingHom.comp_apply,MvPolynomial.eval_C]
  intro k
  rw [RingHom.comp_apply,radial_X,map_add,map_mul,CenterMeet.residue,RingHom.comp_apply,
    MvPolynomial.map_X,MvPolynomial.eval_X,g,zero_mul,zero_add,
    RingHom.comp_apply,MvPolynomial.map_C,MvPolynomial.eval_C,RingHom.comp_apply,MvPolynomial.eval_X]

theorem radius_lift (L : ProjectiveMarks.Window W j) (i : Fin 2) (g : z 0 = 0) :
    ∃ y : SpecOf K ⟶ SpecOf (RingOf L i), y ≫ within L i = ofRing (residue z) := by
  have u : IsUnit ((residue z) (filterPoly L i)) := by
    have t := DFunLike.congr_fun (radial_closed (W j) i g) L.mask
    rw [RingHom.comp_apply,RingHom.comp_apply,L.one,map_one] at t
    exact t.symm ▸ isUnit_one
  let φ : RingOf L i →+* K := IsLocalization.Away.lift _ u
  have w : φ.comp (restrictRing L i) = residue z := IsLocalization.Away.lift_comp _ u
  refine ⟨ofRing φ,?_⟩
  change ofRing φ ≫ ofRing (restrictRing L i) = _
  rw [compose,w]
end

end
end EPI.Incidence.Coble.RulingPoint
