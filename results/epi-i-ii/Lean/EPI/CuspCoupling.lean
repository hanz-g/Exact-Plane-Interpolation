import EPI.CuspNinth
import EPI.CuspTangent
import EPI.TorsionTranslate

/-! A slow sextic supplies the missing column by multiplication. Only its linear jet needs a normalized specialization. The sextic itself need not extend. -/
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

/-- A normalized tangent of the slow curve at the moving first point. -/
structure Coupled (p : Place S K L) (x : Point K) (w : Ten → L × L) (s : R L)
    (ℓ : R K) : Prop where
  member : s ∈ sections w slow
  tangent : Coeff p ℓ (top 1 (shift (w 0) s))
  balance : Balanced x ℓ

variable {ℓ : R K} {x : Point K}

theorem Coupled.linear (u : Coupled p x w s ℓ) : ℓ.IsHomogeneous 1 := by
  have q := u.tangent.top_pair 1
  rw [show top 1 (top 1 (shift (w 0) s)) = top 1 (shift (w 0) s) from
    homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous 1 _)] at q
  have r : ℓ = top 1 ℓ := by
    ext i
    exact (u.tangent i).unique (q i)
  exact r.symm ▸ (show (top 1 ℓ).IsHomogeneous 1 from homogeneousComponent_isHomogeneous 1 _)

theorem edge_related (h : Coeff p f g) (i : EPIShared.ActualAtSitesMatrix.Row (ordersOf partner)) :
    Related p (edge f i) (edge g i) := by
  unfold edge
  split
  · exact h _
  exact Related.zero _

theorem product_jet (u : s ∈ sections w slow) (c : g ∈ sections w neighbour) :
    top 9 (shift (w 0) (s*g)) =
      top 1 (shift (w 0) s) * top 8 (shift (w 0) g) := by
  have b : s ∈ markedIdeal (w 0) ^ 1 := first_order (d:=6) (m:=1) (n:=2) u
  have h : g ∈ markedIdeal (w 0) ^ 8 := first_order (d:=12) (m:=8) (n:=3) c
  have t := initial_mul b h
  rw [show (1:ℕ)+8 = 9 from rfl] at t
  exact t

theorem product_member (u : s ∈ sections w slow) (c : g ∈ sections w neighbour) :
    s*g ∈ sections w relaxed := by
  rw [← widen]
  exact sections_mul (by decide) (by decide) u c

theorem Coupled.jump (t : MarkedPair p (site (point e)) w)
    (u : Coupled p (point e) w s ℓ) (a : f ∈ sections (site (point e)) neighbour)
    (b : f ≠ 0) (c : g ∈ sections w neighbour) (l : Coeff p f g) :
    (jetMatrix (site (point e)) (ordersOf partner) 19).rank <
    (jetMatrix w (ordersOf partner) 19).rank := by
  have z := (l.translated t 0).top_pair 8
  rw [first_site,unshift] at z
  have y : Coeff p (ℓ * top 8 f)
      (top 1 (shift (w 0) s) * top 8 (shift (w 0) g)) :=
    (polynomialLink p).mul u.tangent z
  apply (t.entries _ _).rank_jump (edge_related y)
  · rw [edge_image (u.linear.mul (homogeneousComponent_isHomogeneous 8 f))]
    rintro ⟨P,m,q⟩
    rw [first_site,unshift] at q
    exact obstruction e u.balance a b m q
  · rw [edge_image ((homogeneousComponent_isHomogeneous 1 _).mul
      (homogeneousComponent_isHomogeneous 8 _))]
    exact ⟨s*g,product_member u.member c,product_jet u.member c⟩

end
end EPI.Incidence.Coble.Cusp
