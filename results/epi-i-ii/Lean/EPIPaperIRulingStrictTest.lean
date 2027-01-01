import EPIPaperIRulingRead

/-! A map to the exceptional chart is on the strict transform scheme exactly when the homogeneous residual test vanishes. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.ModifiedChart
open EPI.Incidence.Coble.BridgeProduct
open EPI.Incidence.Coble.ProjectiveRows
open EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.LabelFrame
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees
open Polynomial
universe u
variable {K : Type u} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A B : Type u} [CommRing A] [CommRing B] {x y z : A}
variable {ρ : Plane K →+* A}

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec contract Rees)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.PlaneBase (ofRing)

variable {U Y : Scheme.{u}} {J D : U.IdealSheafData}
variable {p : Y ⟶ U} {q : Y ⟶ SpecOf (Plane K)}
variable {r : Roof J (baseCentre S) p q} {C : Charts S}
variable {w : SpecOf A ⟶ Y} {P : SpecOf A ⟶ J.blowup}

theorem lift_le (f : B →+* A) (g : SpecOf B ⟶ U) [IsClosedImmersion g]
    (t : SpecOf A ⟶ U) (h : ofRing f ≫ g = t) : g.ker ≤ t.ker := by
  rw [← h,← map_ker]
  exact (map_gc g _ _).mp ((le_ker_iff_comap_eq_bot _ g).mp le_rfl |>.le.trans bot_le)

theorem local_test {φ : Surface i S →+* A} (e : φ.comp (onSurface S i) = ρ)
    (b : φ (onFace i S X) = x) :
    (slice S i).ker ≤ (ofRing φ).ker ↔
      ModelPoint S ρ (leftCoord i x) (rightCoord i x) := by
  rw [← point_iff]
  constructor
  · intro h
    obtain ⟨ψ,k⟩ := reverse (IsClosedImmersion.lift _ _ h)
    have f : ψ.comp (cut S i) = φ := by
      refine faithful (A:=Surface i S) (B:=A) ?_
      rw [← compose,k]
      exact IsClosedImmersion.lift_fac _ _ _
    rw [← f] at e b
    exact ⟨ψ,⟨e,b⟩,fun _ t => chart_ext (t.1.trans e.symm) (t.2.trans b.symm)⟩
  rintro ⟨ψ,⟨l,u⟩,_⟩
  apply lift_le ψ
  rw [slice,compose]
  exact congrArg _ (surface_ext (l.trans e.symm) (u.trans b.symm))

theorem Read.strict [IsLocallyNoetherian U] [IsOpenImmersion p] [IsOpenImmersion q]
    (a : Entire S) (u : J.comap p = (sheaf (baseCentre S)).comap q)
    (v : D.comap p = (Hypersurface.principal (whole S)).comap q)
    (h : Read r C w ρ P i x) :
    (J.blowupMap D.subschemeι).ker ≤ P.ker ↔
      ModelPoint S ρ (leftCoord i x) (rightCoord i x) := by
  obtain ⟨φ,e,b,⟨l,_,rfl,k⟩⟩ := h
  let t : SpecOf A ⟶ region r (C i) := pullback.lift l (ofRing φ) k
  have d : t ≫ toModification r (C i) = l ≫ r.ambient := pullback.lift_fst_assoc ..
  have c : t ≫ toFace r (C i) = ofRing φ := pullback.lift_snd ..
  rw [← local_test e b,le_ker_iff_comap_eq_bot,le_ker_iff_comap_eq_bot,
    ← d,← c,comap_comp,comap_comp (slice _ _).ker,on_region r _ a u v]

end
end EPI.Incidence.Coble.RulingPoint
