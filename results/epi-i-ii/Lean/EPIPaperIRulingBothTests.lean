import EPIPaperIRulingInfinity

/-! The slow and fast tests use the very same direction of the ambient blowup even though their contact orders differ. -/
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

variable [IsLocallyNoetherian U] [IsOpenImmersion p] [IsOpenImmersion q]

theorem test_at {Z : Scheme.{u}} (i : Face) (z : SpecOf A ⟶ Z)
    (g : Z ⟶ J.blowup) [Flat g] (k : Z ⟶ SpecOf (Surface i S)) [kflat : Flat k]
    (a : Entire S)
    (u : J.comap (g ≫ J.blowupToBase) = (sheaf (baseCentre S)).comap (k ≫ faceMap S i))
    (v : D.comap (g ≫ J.blowupToBase) = (principal (whole S)).comap (k ≫ faceMap S i))
    (φ : Surface i S →+* A) (b : z ≫ g = P) (c : z ≫ k = ofRing φ)
    (e : φ.comp (onSurface S i) = ρ) (l : φ (onFace i S X) = x) :
    (J.blowupMap D.subschemeι).ker ≤ P.ker ↔
      ModelPoint S ρ (leftCoord i x) (rightCoord i x) := by
  rw [← local_test e l,le_ker_iff_comap_eq_bot,le_ker_iff_comap_eq_bot,
    ← b,← c,comap_comp,comap_comp (slice _ _).ker,transfer J D _ _ a u v]

theorem Read.shared {n : ℕ} {T : Expansion K n} (b : T.base = S.base)
    (a : Entire T) (u : J.comap p = (sheaf (baseCentre S)).comap q)
    (v : D.comap p = (principal (whole T)).comap q) (h : Read r C w ρ P i x) :
    (J.blowupMap D.subschemeι).ker ≤ P.ker ↔
      ModelPoint T ρ (leftCoord i x) (rightCoord i x) := by
  obtain ⟨φ,e,z,⟨l,_,rfl,k⟩⟩ := h
  let t : SpecOf A ⟶ region r (C i) := pullback.lift l (ofRing φ) k
  have d : t ≫ toModification r (C i) = l ≫ r.ambient := pullback.lift_fst_assoc ..
  have c : t ≫ toFace r (C i) = ofRing φ := pullback.lift_snd ..
  have j : J.comap (toModification r (C i) ≫ J.blowupToBase) =
      (sheaf (baseCentre S)).comap (toFace r (C i) ≫ faceMap S i) := by
    rw [toModification_over,toFace_over,comap_comp J,comap_comp (sheaf _),u]
  have g : D.comap (toModification r (C i) ≫ J.blowupToBase) =
      (principal (whole T)).comap (toFace r (C i) ≫ faceMap S i) := by
    rw [toModification_over,toFace_over,comap_comp D,comap_comp (principal _),v]
  have ok : Flat (toFace r (C i)) := inferInstance
  obtain ⟨B,f⟩ := S
  obtain ⟨L,y⟩ := T
  change L = B at b
  subst L
  cases i <;> refine test_at _ t _ _ (kflat:=ok) a j g φ d c e z

end
end EPI.Incidence.Coble.RulingPoint
