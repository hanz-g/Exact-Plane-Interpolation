import EPI.CuspScalar

/-! The normal class pairs with a quartic by one endpoint difference. The special jet image annihilates this functional on every linear combination. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

open Module EPIShared.ActualAtSitesMatrix
variable {n k d : ℕ} {ι : Type} [Fintype ι]

variable {x : ι → R K} {y : ι → R L}

open EPI.Leading
variable {j ℓ : R K} {r' : R L}

variable {u : Point K} {t : MarkedPair p (site (point e)) w}

def diff (u : Point K) : R K →ₗ[K] K where
  toFun f := u 0 ^ 2 * atStart (top 2 f) - 2 * pairs u * atEnd u (top 2 f)
  map_add' a b := by simp only [atStart,atEnd,map_add];ring
  map_smul' c f := by
    rw [map_smul]
    simp only [atStart,atEnd,smul_eq_mul,smul_eq_C_mul,map_mul,eval_C,
      RingHom.id_apply]
    ring

theorem column_relation (u : Point K) (ℓ : R K) :
    lineColumn (site u) f ℓ = tip decic (ℓ * top 2 f) := by
  change tip decic (ℓ * top 2 (shift (site u 0) f)) = _
  rw [first_site,unshift]

theorem difference_zero (z : Balanced (point e) ℓ) (l : ℓ.IsHomogeneous 1)
    (b : r ∈ ambient K 10) (h : jetMap (site (point e)) decic r = lineColumn
      (site (point e)) f ℓ) : diff (point e) f = 0 := by
  rw [column_relation] at h
  have a : (ℓ * top 2 f).IsHomogeneous 3 := l.mul (homogeneousComponent_isHomogeneous 2 _)
  obtain ⟨k,b'⟩ := tip_recover (m:=3) (n:=3) (v:=site (point e)) b a h
  rw [first_site,unshift] at b'
  have q := exhausted e k rfl
  change (point e 0)^7 * atStart (top 3 r) = pairs (point e)^3 * atEnd (point e) (top 3 r) at q
  rw [b',show atStart (ℓ * top 2 f) = atStart ℓ * atStart (top 2 f) from map_mul _ _ _,
    show atEnd (point e) (ℓ * top 2 f) = atEnd (point e) ℓ * atEnd (point e) (top 2 f)
      from map_mul _ _ _] at q
  apply sub_eq_zero.mpr
  have c : point e 0 ≠ 0 := (opens e).base
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 5 c) z.normalized)
  calc
    _ = (point e 0)^7 * (atStart ℓ * atStart (top 2 f)) := by ring
    _ = _ := q
    _ = (pairs (point e)^2 * atEnd (point e) ℓ) *
        (pairs (point e) * atEnd (point e) (top 2 f)) := by ring
    _ = _ := by rw [← z.equation]; ring

theorem Detached.annihilate (a : Detached (site (point e)) decic x)
    (z : Balanced (point e) ℓ) (l : ℓ.IsHomogeneous 1)
    (b : lineColumn (site (point e)) f ℓ ∈ LinearMap.range
      (jets (site (point e)) decic x).mulVecLin) : diff (point e) f = 0 := by
  obtain ⟨c,t⟩ := b
  rw [mulVecLin_apply,jets_apply] at t
  exact difference_zero z l ((ambient K 10).sum_mem fun i _ =>
    (ambient K 10).smul_mem _ (a.bound i)) t

theorem line_pair (t : MarkedPair p (site (point e)) w)
    (h : Coeff p f g) (b : Coeff p ℓ r') (i : Row (ordersOf decic)) :
    Related p (lineColumn (site (point e)) f ℓ i) (lineColumn w g r' i) :=
  tip_compatible (show Coeff p (ℓ * top 2 (shift (site (point e) 0) f))
    (r' * top 2 (shift (w 0) g)) from (polynomialLink p).mul b
      ((h.translated t 0).top_pair 2)) decic i

end
end EPI.Incidence.Coble.Cusp
