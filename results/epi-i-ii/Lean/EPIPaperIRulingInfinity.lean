import EPIPaperIRulingOld

/-! Test the old divisor on arbitrary ring-valued points. Its intersection with each exceptional projective line is the point at infinity. -/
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

open EPI.Incidence.Coble.Hypersurface (principal)
variable {O : J.blowup.IdealSheafData}

theorem principal_bot (x : A) : principal x = ⊥ ↔ x = 0 := by
  have l : Function.Injective (Scheme.ΓSpecIso (.of A)).inv.hom :=
    (ConcreteCategory.bijective_of_isIso _).injective
  rw [principal,BlowCenter.sheaf,Ideal.map_span,Set.image_singleton,← equivOfIsAffine_symm_apply,
    ← BotHomClass.map_bot (equivOfIsAffine (X:=SpecOf A)).symm,EquivLike.apply_eq_iff_eq,
    Ideal.span_singleton_eq_bot,map_eq_zero_iff _ l]

theorem Read.oldValue [IsOpenImmersion p] (a : Entire S)
    (u : J.comap p = (sheaf (baseCentre S)).comap q)
    (d : D.comap p = (principal (stepOnPlane K)).comap q)
    (v : O * ModifiedChart.exceptional J = D.comap J.blowupToBase)
    (h : Read r C w ρ P i x) : O.comap P = principal (rightCoord i x) := by
  obtain ⟨φ,_,rfl,⟨l,_,rfl,k⟩⟩ := h
  let t : SpecOf A ⟶ region r (C i) := pullback.lift l (ofRing φ) k
  have j : t ≫ toModification r (C i) = l ≫ r.ambient := pullback.lift_fst_assoc ..
  have c : t ≫ toFace r (C i) = ofRing φ := pullback.lift_snd ..
  rw [← j,comap_comp,old_on_chart r _ a u d v,
    ← comap_comp,c,PlaneBase.ofRing,Hypersurface.pull]
  cases i <;> simp only [verticalRatio,rightCoord,map_one]

theorem Read.old [IsOpenImmersion p] (a : Entire S)
    (u : J.comap p = (sheaf (baseCentre S)).comap q)
    (d : D.comap p = (principal (stepOnPlane K)).comap q)
    (v : O * ModifiedChart.exceptional J = D.comap J.blowupToBase)
    (h : Read r C w ρ P i x) : O ≤ P.ker ↔ rightCoord i x = 0 := by
  rw [le_ker_iff_comap_eq_bot,h.oldValue a u d v,principal_bot]

end
end EPI.Incidence.Coble.RulingPoint
