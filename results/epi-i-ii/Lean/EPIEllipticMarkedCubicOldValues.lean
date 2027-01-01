import EPIEllipticMarkedCubicOldRatio

/-! Pointwise agreement on the two old binary cubics allows an arbitrary common nonzero local-frame scalar. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R] {δ : Fin 6 → PowerSeries K}
  {b : RawContacts δ R} (p : OldRuling b)
open PowerSeries
variable {Z U V : PowerSeries K} {z : K}

def OldRuling.Specializes (z : K) (Z U V : PowerSeries K) : Prop :=
  ∃ d : K, d ≠ 0 ∧
    constantCoeff (U-b.r*Z) = d * value p.X z 1 ∧
    constantCoeff (V-b.s*Z) = d * value p.Y z 1

theorem OldRuling.tangent_label (v : z ≠ 0) (h : p.Specializes z Z U V) :
    b.TangentLabel Z U V (z/p.origin) := by
  obtain ⟨d,hd,x,y⟩ := h
  have e (j : R →+* K) :
      constantCoeff (b.linearForm Z U V (j b.y / j b.x)) = d * p.line j z := by
    rw [RawContacts.linearForm,map_sub,map_mul,constantCoeff_C,x,y,OldRuling.line]
    ring
  obtain ⟨n,t⟩ := p.ratio v
  unfold RawContacts.TangentLabel
  dsimp only
  rw [e,e,t,mul_left_comm d (z/p.origin)]
  exact ⟨mul_ne_zero hd n,rfl⟩

theorem OldRuling.smooth_label [IsDomain R] (l : IsUnit (δ 5)) (v : z ≠ 0)
    (h : p.Specializes z Z U V) :
    (b.axes l).Label Z U V (z/p.origin) :=
  (b.label_iff Z U V l _).mpr (p.tangent_label v h)

end
end EPI.Elliptic.MarkedCubic
