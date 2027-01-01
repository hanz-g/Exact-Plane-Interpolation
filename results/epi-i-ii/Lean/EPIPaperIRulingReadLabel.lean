import EPIPaperIRulingPhysicalLabels

/-! Read the canonical label on either of the two blowup charts. -/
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

variable {e : FieldOfDefinition →+* K} {w₀ : SpecOf K ⟶ Y}
variable {B₀ D' : U.IdealSheafData}
variable {r₀ : Roof J (baseCentre F) p q} {C₀ : Charts F}
variable {z : SpecOf K ⟶ J.blowup} {x : K}

theorem Describes.here (m : Describes r₀ C₀ w₀ ξ M) (x : K) :
    Read r₀ C₀ w₀ ξ (value M x) .bridge x := by
  have v := m (RingHom.id K) x
  have u : ofRing (RingHom.id K) = 𝟙 (SpecOf K) := Spec.map_id _
  rw [u,Category.id_comp] at v
  exact v

theorem Read.label (l : Span F p q O B₀) (m : Describes r₀ C₀ w₀ ξ M)
    (h : Read r₀ C₀ w₀ ξ z i x) (j : Fin 11) :
    LabelAt M e F E ξ z j ↔ Tagged e F E ξ (leftCoord i x) (rightCoord i x) j := by
  have := l.left
  have := l.right
  cases i with
  | bridge =>
    have v : z = value M x := (h.compare l.entire (m.here x)).mpr (mul_comm x 1)
    rw [v]
    exact label_finite M x j
  | old =>
    by_cases n : x = 0
    · subst x
      exact label_peak M ((h.old l.entire l.centre l.parameter l.total).mpr rfl) j
    have v : z = value M x⁻¹ := (h.compare l.entire (m.here x⁻¹)).mpr (by
      change (1 : K)*1 = x*x⁻¹
      rw [one_mul,mul_inv_cancel₀ n])
    rw [v,label_finite]
    simpa only [leftCoord,rightCoord,mul_one,mul_inv_cancel₀ n] using
      (tag_scale (F:=F) (E:=E) (ξ:=ξ) (e:=e) n x⁻¹ 1 j).symm

theorem Read.mark [IsLocallyNoetherian U] [CharZero K] (l : Span F p q O B₀)
    (a : Centered F p q w₀ ξ k) (m : Describes r₀ C₀ w₀ ξ M)
    (u : D.comap p = (Hypersurface.principal (whole F)).comap q)
    (g : D'.comap p = (Hypersurface.principal (whole E)).comap q) (b : Entire E) (v : E.base = F.base)
    (h : Read r₀ C₀ w₀ ξ z i x) (j : Fin 11) :
    Mark J O (residual J D) (residual J D') e k z j ↔
      Tagged e F E ξ (leftCoord i x) (rightCoord i x) j := by
  have := l.left
  rw [mark_iff (observes l a m rfl l.entire u) (observes l a m v b g),
    and_iff_right (h.base.1.trans a.point)]
  exact h.label l m j

end
end EPI.Incidence.Coble.RulingPoint
