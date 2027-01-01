import EPIPaperIRulingHomogeneous

/-! An actual old point fixes infinity. The joint pair of actual strict transforms therefore determines the fast labels independently of coordinates. -/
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

def Peak (J : U.IdealSheafData) (O I : J.blowup.IdealSheafData)
    (k : SpecOf K ⟶ U) :=
  ∃ z : SpecOf K ⟶ J.blowup, z ≫ J.blowupToBase = k ∧ O ≤ z.ker ∧ I ≤ z.ker

abbrev value (M : Axis J O k) (x : K) := M.atValue (RingHom.id K) x

structure Presents (M : Axis J O k) (I : J.blowup.IdealSheafData)
    (S : Expansion K m) (ξ : Plane K →+* K) : Prop where
  pole : Peak J O I k ↔ ModelPoint S ξ 1 0
  finite : ∀ x, I ≤ (value M x).ker ↔ ModelPoint S ξ x 1

theorem transition (p : Presents M I F ξ) (q : Presents M L E ξ)
    (s : Presents N I G η) (t : Presents N L H η) :
    ∃ a b : K, Matches F E ξ G H η a b ∧ ∀ x, value M x = value N (a*x+b) := by
  obtain ⟨a,b,n,j⟩ := affine M N
  have w (x : K) : value M x = value N (a*x+b) := j (RingHom.id K) x
  refine ⟨a,b,⟨n,fun x y => ⟨homogeneous (by decide) n (s.pole.symm.trans p.pole) ?_ x y,
    homogeneous (by decide) n (t.pole.symm.trans q.pole) ?_ x y⟩⟩,w⟩
  · intro x
    rw [← s.finite,← p.finite,w]
  intro x
  rw [← t.finite,← q.finite,w]

variable {e : FieldOfDefinition →+* K} [CharZero K]

omit [CharZero K] in
theorem tag_scale {a : K} (h : a ≠ 0) (x y : K) (j : Fin 11) :
    Tagged e F E ξ (a*x) (a*y) j ↔ Tagged e F E ξ x y j := by
  unfold Tagged
  apply exists_congr
  intro R
  apply and_congr_right
  intro _
  have eq (t u : K) : t*(a*x) + u*(a*y) = a*(t*x + u*y) := by ring
  rw [FastContacts.Hit,FastContacts.Hit,FastContacts.Frame.right,FastContacts.Frame.left,
    FastContacts.Frame.right,FastContacts.Frame.left,eq,eq,mul_left_comm _ a,
    mul_right_inj' h]

theorem at_infinity (p : Presents M I F ξ) (q : Presents M L E ξ)
    (s : Presents N I G η) (t : Presents N L H η) (j : Fin 11) :
    Tagged e F E ξ 1 0 j ↔ Tagged e G H η 1 0 j := by
  obtain ⟨a,b,m,_⟩ := transition p q s t
  have v := m.tag (e:=e) 1 0 j
  rw [mul_one,mul_zero,add_zero] at v
  apply v.trans
  simpa only [mul_one,mul_zero] using tag_scale (F:=G) (E:=H) (ξ:=η) (e:=e) m.unit 1 0 j

end
end EPI.Incidence.Coble.RulingPoint
