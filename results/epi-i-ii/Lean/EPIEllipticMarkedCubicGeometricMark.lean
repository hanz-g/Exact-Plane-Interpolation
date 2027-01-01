import EPIEllipticMarkedCubicOldValues
import EPIEllipticMarkedCubicReadOriginalPoints

/-! Read a section of the original projective chart through the two old binary cubics. Its input parameter is precisely the special coordinate on the old component. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R] [IsDomain R] {δ : Fin 6 → PowerSeries K}
  {b : RawContacts δ R} (p : OldRuling b)
open PowerSeries Binary
open scoped LaurentSeries
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
local notation "ι" => includePS K
local notation "ψ" => algebraMap (LaurentSeries K) S

def OldRuling.Section (z : K) (r t : S) : Prop :=
  ∃ Z U V : PowerSeries K, Z ≠ 0 ∧ raw δ Z U V = 0 ∧
    ψ (ι U) = r * ψ (ι Z) ∧ ψ (ι V) = t * ψ (ι Z) ∧ p.Specializes z Z U V

def OldRuling.Marked (z : K) (m : Mark S) : Prop :=
  match m with
  | none => z = p.origin
  | some (r,t) => p.Section z r t

theorem OldRuling.point_of_section (l : IsUnit (δ 5)) {r t : S} {z : K} (v : z ≠ 0)
    (h : p.Section z r t) :
    OldPoint δ (b.axes l) (z / p.origin) r t := by
  obtain ⟨Z,U,V,x,y,a,d,m⟩ := h
  exact ⟨Z,U,V,x,y,a,d,p.smooth_label l v m⟩

theorem OldRuling.mark_of_section (l : IsUnit (δ 5)) {m : Mark S} {z : K} (v : z ≠ 0)
    (h : p.Marked z m) :
    OldMark δ (b.axes l) (z / p.origin) m := by
  cases m with
  | none =>
    change z = p.origin at h
    exact h.symm ▸ div_self p.unit
  | some u =>
    obtain ⟨r,t⟩ := u
    exact p.point_of_section l (r:=r) (t:=t) v h

end
end EPI.Elliptic.MarkedCubic
