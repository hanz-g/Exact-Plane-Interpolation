import EPI.IncidenceQuadratic
import EPI.IncidenceSystem

/-! The two residue maps used for the sample, and arbitrary entrywise lifting of a residue inverse. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

abbrev O := Quad ℤ_[13]
abbrev k := Quad (ZMod 13)
abbrev R₂₀ := Quad (ZMod (13^20))

abbrev red : O →+* k := change PadicInt.toZMod
abbrev high : O →+* R₂₀ := change (PadicInt.toZModPow 20)

theorem first : Modulus (13 : O) red := by
  simpa only [map_ofNat,map_natCast,Nat.cast_ofNat] using (reduction (p:=13)).quad

theorem twenty : Modulus ((13 : O)^20) high := by
  simpa only [map_pow,map_ofNat,map_natCast,Nat.cast_ofNat] using (reductions (p:=13) 20).quad

theorem complete : Complete (13 : O) := by
  simpa only [map_ofNat,map_natCast,Nat.cast_ofNat] using (adic (p:=13)).quad

def entry {R : Type*} [CommRing R] (a b : ℕ) : Quad R := ⟨a,b⟩

theorem change_entry {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b : ℕ) : change f (entry a b) = entry a b := by
  ext <;> simp [entry]

def representative (x : k) : O := entry x.re.val x.im.val

@[simp] theorem section_red (x : k) : red (representative x) = x := by
  rw [representative,red,change_entry]
  simp [entry]

theorem lift_inverse {s : Point k} (a : IsUnit (jac s).det) :
    ∃ B : Matrix Index Index O, Chart (13 : O) red system s B := by
  obtain ⟨C,h,_⟩ := isUnit_iff_exists.mp ((jac s).isUnit_iff_isUnit_det.mpr a)
  refine ⟨C.map representative,first,?_⟩
  have y : (C.map representative).map red = C := by ext i j : 1; exact section_red _
  rw [y]
  exact h

end Marked

end
end EPI.Incidence
