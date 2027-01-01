import EPI.CuspLine

/-! Read the normal equation from the two decic columns. The second column is outside the old image, so the first coordinate is a valid projective normalization. -/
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

theorem Probe.read (u : Probe (point e) f)
    (h : Detached (site (point e)) decic x) (l : ℓ.IsHomogeneous 1)
    (b : lineColumn (site (point e)) f ℓ ∈ LinearMap.range
      (jets (site (point e)) decic x).mulVecLin) :
    2 * point e 0 ^ 5 * atStart ℓ = pairs (point e) ^ 2 * atEnd (point e) ℓ := by
  obtain ⟨c,t⟩ := b
  rw [mulVecLin_apply,jets_apply] at t
  have z : ∑ i, c i • x i ∈ ambient K 10 :=
    (ambient K 10).sum_mem fun i _ => (ambient K 10).smul_mem _ (h.bound i)
  have a : (ℓ * top 2 (shift (site (point e) 0) f)).IsHomogeneous 3 :=
    l.mul (homogeneousComponent_isHomogeneous 2 _)
  obtain ⟨r,w⟩ := tip_recover (m:=3) (n:=3) (v:=site (point e)) z a t
  rw [first_site,unshift,unshift] at w
  exact u.normal r w

theorem Probe.outside (u : Probe (point e) f) (h : Detached (site (point e)) decic x)
    [CharZero K] : lineColumn (site (point e)) f (coord K 1) ∉ LinearMap.range
      (jets (site (point e)) decic x).mulVecLin := by
  intro b
  have r := u.read h (isHomogeneous_X _ _) b
  have c : point e 0 ≠ 0 := (opens e).base
  simp [atStart,atEnd,c] at r

theorem Probe.balanced (u : Probe (point e) f) (h : Detached (site (point e)) decic x)
    {d : K} (b : lineColumn (site (point e)) f (coord K 0 + d • coord K 1) ∈
      LinearMap.range (jets (site (point e)) decic x).mulVecLin) :
    Balanced (point e) (coord K 0 + d • coord K 1) := by
  have a : (coord K 0 + d • coord K 1).IsHomogeneous 1 :=
    (forms K 2 1).add_mem (isHomogeneous_X _ _) ((forms K 2 1).smul_mem _ (isHomogeneous_X _ _))
  have l := u.read h a b
  refine ⟨fun e' => ?_,l⟩
  rw [e',mul_zero] at l
  have q : point e 4 ≠ 0 := (opens e).top
  have r : atEnd (point e) (coord K 0 + d • coord K 1) = point e 4 := by
    simp [atEnd,coord,smul_eq_C_mul]
  rw [r] at l
  exact mul_ne_zero (pow_ne_zero 2 (pairs_ne e)) q l.symm

end
end EPI.Incidence.Coble.Cusp
