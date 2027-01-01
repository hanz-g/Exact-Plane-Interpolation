import EPIPaperIRulingBoth

/-! Express the fast label using only the two closed subschemes of the modification, the old divisor and the projection. -/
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

variable {e : FieldOfDefinition →+* K} {z z' : SpecOf K ⟶ J.blowup} {i₀ j₀ : Fin 11}

def Mark (J : U.IdealSheafData) (O I L : J.blowup.IdealSheafData)
    (e : FieldOfDefinition →+* K) (k : SpecOf K ⟶ U) (z : SpecOf K ⟶ J.blowup) (j : Fin 11) :=
  z ≫ J.blowupToBase = k ∧
  ∃ (M : Axis J O k) (F : Expansion K 11) (E : Expansion K 1) (ξ : Plane K →+* K),
    Presents M I F ξ ∧ Presents M L E ξ ∧ LabelAt M e F E ξ z j

variable [CharZero K]

theorem mark_iff (p : Presents M I F ξ) (q : Presents M L E ξ) :
    Mark J O I L e k z i₀ ↔ z ≫ J.blowupToBase = k ∧ LabelAt M e F E ξ z i₀ := by
  constructor
  · rintro ⟨h,N,G,H,η,s,t,j⟩
    exact ⟨h,carry s t p q j⟩
  exact fun h => ⟨h.1,M,F,E,ξ,p,q,h.2⟩

theorem mark_unique (s : Mark J O I L e k z i₀) (t : Mark J O I L e k z j₀) : i₀ = j₀ := by
  obtain ⟨_,M,F,E,ξ,p,q,h⟩ := s
  have l := ((mark_iff p q).mp t).2
  rcases h with ⟨a,b⟩|⟨x,rfl,b⟩
  · exact tag_unique b ((label_peak _ a _).mp l) (.inl one_ne_zero)
  exact tag_unique b ((label_finite _ x _).mp l) (.inr one_ne_zero)

theorem mark_injective
    (u : ∃! y : SpecOf K ⟶ J.blowup, y ≫ J.blowupToBase = k ∧ O ≤ y.ker)
    (s : Mark J O I L e k z i₀) (t : Mark J O I L e k z' i₀) : z = z' := by
  obtain ⟨d,M,F,E,ξ,p,q,h⟩ := s
  obtain ⟨d',l⟩ := (mark_iff p q).mp t
  rcases h with ⟨a,b⟩|⟨x,rfl,b⟩ <;> rcases l with ⟨v,w⟩|⟨y,rfl,w⟩
  · exact u.unique ⟨d,a⟩ ⟨d',v⟩
  · have g := tag_direction b w
    simp only [mul_one,zero_mul,one_ne_zero] at g
  · have g := tag_direction b w
    simp only [mul_zero,mul_one,zero_ne_one] at g
  have g := tag_direction b w
  rw [mul_one,one_mul] at g
  rw [g]

end
end EPI.Incidence.Coble.RulingPoint
