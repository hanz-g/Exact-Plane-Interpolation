import EPIPaperIRulingInvariant

/-! The label of a point of the physical blowup is invariant under simultaneous changes of the two strict-transform presentations. -/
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

variable {O I L : J.blowup.IdealSheafData} {k : SpecOf K ⟶ U}
variable {ξ η : Plane K →+* K}
variable {M N : Axis J O k}
variable {F G : Expansion K 11} {E H : Expansion K 1}

variable {e : FieldOfDefinition →+* K} [CharZero K]

def LabelAt (M : Axis J O k) (e : FieldOfDefinition →+* K) (F : Expansion K 11)
    (E : Expansion K 1) (ξ : Plane K →+* K) (z : SpecOf K ⟶ J.blowup) (j : Fin 11) :=
  (O ≤ z.ker ∧ Tagged e F E ξ 1 0 j) ∨
    ∃ x, z = value M x ∧ Tagged e F E ξ x 1 j

theorem carry (p : Presents M I F ξ) (q : Presents M L E ξ)
    (s : Presents N I G η) (t : Presents N L H η)
    {z : SpecOf K ⟶ J.blowup} {j : Fin 11}
    (h : LabelAt M e F E ξ z j) : LabelAt N e G H η z j := by
  rcases h with ⟨a,v⟩|⟨x,u,h⟩
  · exact .inl ⟨a,(at_infinity p q s t _).mp v⟩
  obtain ⟨a,b,m,r⟩ := transition p q s t
  exact .inr ⟨a*x+b,u.trans (r x),by simpa only [mul_one] using (m.tag x 1 j).mp h⟩

theorem intrinsic (p : Presents M I F ξ) (q : Presents M L E ξ)
    (s : Presents N I G η) (t : Presents N L H η)
    (z : SpecOf K ⟶ J.blowup) (j : Fin 11) :
    LabelAt M e F E ξ z j ↔ LabelAt N e G H η z j :=
  ⟨carry p q s t,carry s t p q⟩

omit [CharZero K] in
theorem avoids_old (M : Axis J O k) (x : K) : ¬ O ≤ (value M x).ker := by
  rw [le_ker_iff_comap_eq_bot,value,M.avoids]
  intro h
  have w : Hypersurface.principal (1 : K) = ⊥ := (ModifiedCentre.unit_ideal isUnit_one).trans h
  exact one_ne_zero ((principal_bot _).mp w)

omit [CharZero K] in
theorem label_finite (M : Axis J O k) (x : K) (j : Fin 11) :
    LabelAt M e F E ξ (value M x) j ↔ Tagged e F E ξ x 1 j := by
  constructor
  · rintro (⟨h,_⟩|⟨y,u,v⟩)
    · exact (avoids_old M x h).elim
    obtain rfl := M.inj _ u
    exact v
  exact fun h => .inr ⟨_,rfl,h⟩

omit [CharZero K] in
theorem label_peak (M : Axis J O k) {z : SpecOf K ⟶ J.blowup}
    (u : O ≤ z.ker) (j : Fin 11) :
    LabelAt M e F E ξ z j ↔ Tagged e F E ξ 1 0 j := by
  constructor
  · rintro (⟨_,y⟩|⟨x,rfl,_⟩)
    · exact y
    exact (avoids_old M x u).elim
  exact fun h => .inl ⟨u,h⟩

end
end EPI.Incidence.Coble.RulingPoint
