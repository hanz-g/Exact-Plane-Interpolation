import EPIEllipticMarkedCubicOldSimpleParameter

/-! Two length-two old restrictions of the primitive sections suffice. No contact vector, transverse derivative, node, tangent slope or discriminant data are supplied. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R]
variable {u x y : R}
variable (p : OldJets (K := K) u x y)
open PowerSeries
variable {δ : Fin 6 → PowerSeries K}

structure OldJets.Chart (δ : Fin 6 → PowerSeries K) where
  φ : PowerSeries K →+* R
  t : R
  prime : Prime u
  reduced : ¬ u ∣ t
  base : φ PowerSeries.X = u*t
  r : PowerSeries K
  s : PowerSeries K
  eqn : raw (φ ∘ δ) 1 (u*x+φ r) (u*y+φ s) = 0
  restrict : ∀ i z, p.j i (φ z) = TrivSqZeroExt.inlHom K K (constantCoeff z)

variable {p} (c : p.Chart δ)

theorem OldJets.Chart.through (i : Bool) : p.endMap i c.t = 0 := by
  apply p.on_old
  rw [← c.base,c.restrict,constantCoeff_X,map_zero]

theorem OldJets.Chart.residue (i : Bool) (z : PowerSeries K) :
    p.endMap i (c.φ z) = constantCoeff z := by
  change (p.j i (c.φ z)).fst = _
  rw [c.restrict]
  rfl

def OldJets.Chart.contacts : RawContacts δ R where
  φ := c.φ
  u := u
  t := c.t
  prime := c.prime
  reduced := c.reduced
  base := c.base
  x := x
  y := y
  r := c.r
  s := c.s
  eqn := c.eqn
  f := p.endMap false
  g := p.endMap true
  bridge := ⟨p.vanishes false,p.vanishes true⟩
  old := ⟨c.through false,c.through true⟩
  first_base := c.residue false
  last_base := c.residue true
  distinct := p.distinct

def OldJets.Chart.ruling : OldRuling c.contacts where
  X := p.X
  Y := p.Y
  start := (p.read false).1
  finish := (p.read true).1
  left := p.direction false
  right := p.direction true
  origin := p.origin
  unit := p.unit
  zero := p.zero

include c in
theorem OldJets.Chart.order [IsDomain R] (l : IsUnit (δ 5)) : OrderTwo (curve δ).Δ :=
  c.contacts.order l

end
end EPI.Elliptic.MarkedCubic
