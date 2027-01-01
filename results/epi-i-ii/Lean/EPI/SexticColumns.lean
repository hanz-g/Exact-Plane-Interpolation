import EPI.SexticPath
import EPI.NativeSections

/-! Write the plane columns as powers of the sextic times standard
monomials. At a fixed power, one of two extreme degrees gives a pivot. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
open EPIShared.ActualAtSitesMatrix BiranII
abbrev BasisIndex (d : ℕ) := Column (d+1)
variable {d : ℕ}

def power (a : BasisIndex d) : ℕ := min (a.2.val / 2) (a.2.rev.val / 4)
def ix (a : BasisIndex d) : ℕ := a.2.val - 2 * power a
def iy (a : BasisIndex d) : ℕ := a.2.rev.val - 4 * power a
def iw (a : BasisIndex d) : ℕ := d - a.1.val

theorem xsplit (a : BasisIndex d) : 2 * power a + ix a = a.2.val := by
  unfold ix power
  omega

theorem ysplit (a : BasisIndex d) : 4 * power a + iy a = a.2.rev.val := by
  unfold iy power
  omega

theorem standard (a : BasisIndex d) : ix a < 2 ∨ iy a < 4 := by
  unfold ix iy power
  omega

theorem weight (a : BasisIndex d) : 6 * power a + iw a + ix a + iy a = d := by
  have h := xsplit a
  have g := ysplit a
  have t := rev_total a.2
  unfold iw
  omega

theorem power_le (a : BasisIndex d) : power a ≤ d/6 := by
  have h := weight a
  omega

theorem index_eq {a b : BasisIndex d} (p : power a = power b)
    (x : ix a = ix b) (y : iy a = iy b) : a = b := by
  have hx : a.2.val = b.2.val := by rw [← xsplit a,← xsplit b,p,x]
  have hy : a.2.rev.val = b.2.rev.val := by rw [← ysplit a,← ysplit b,p,y]
  have h : a.1 = b.1 := Fin.ext (by rw [← rev_total a.2,← rev_total b.2,hx,hy])
  rcases a with ⟨a,j⟩
  rcases b with ⟨b,k⟩
  change a = b at h
  subst b
  rw [show j = k from Fin.ext hx]

def low (a : BasisIndex d) := 2 * iw a + ix a
def high (a : BasisIndex d) := 2 * iw a + 6 * ix a + 5 * iy a
def score (a : BasisIndex d) :=
  if iy a < 4 then 4 * ix a + 3 * iy a else 2 * ix a + 3 * iy a + 3

theorem high_separates {a b : BasisIndex d} (hy : iy a < 4) (p : power a = power b)
    (s : score b ≤ score a) (ne : b ≠ a) : high b < high a := by
  have ha := weight a
  have hb := weight b
  have st := standard b
  have n : ix a ≠ ix b ∨ iy a ≠ iy b :=
    or_iff_not_imp_left.mpr fun h y => ne (index_eq p (not_not.mp h) y).symm
  unfold high
  unfold score at s
  split_ifs at s <;> omega

theorem low_separates {a b : BasisIndex d} (hy : ¬iy a < 4) (p : power a = power b)
    (s : score b ≤ score a) (ne : b ≠ a) : low a < low b := by
  have ha := weight a
  have hb := weight b
  have sa := standard a
  have sb := standard b
  have n : ix a ≠ ix b ∨ iy a ≠ iy b :=
    or_iff_not_imp_left.mpr fun h y => ne (index_eq p (not_not.mp h) y).symm
  unfold low
  unfold score at s
  split_ifs at s <;> omega

end
end EPI.Roster.Direct
