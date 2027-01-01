import EPI.CobleTable

/-! Entries and square minors in the exact row and column order of Lemma 2.3. Formation commutes with every coefficient map. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

variable {R S K : Type*} [CommRing R] [CommRing S] [Field K]

def hasse (v : Ten → R × R) (r : RawRow) (c : ℕ × ℕ) :=
  ((v r.1).1 ^ (c.1 - r.2.1) * (c.1.choose r.2.1 : R)) *
  ((v r.1).2 ^ (c.2 - r.2.2) * (c.2.choose r.2.2 : R))

def square (v : Ten → R × R) (m : ℕ) : Matrix (Fin (dim m)) (Fin (dim m)) R :=
  Matrix.of fun i j => hasse v (rlabel m i.val) (clabel m j.val)

theorem square_map {v : Ten → R × R} {w : Ten → S × S} {f : R →+* S}
    (h : sends f v w) (m : ℕ) : (square v m).map f = square w m := by
  ext i j : 1
  simp only [square,Matrix.map_apply,Matrix.of_apply,hasse,map_mul,map_pow,map_natCast,
    (h _).1,(h _).2]

theorem det_map {v : Ten → R × R} {w : Ten → S × S} {f : R →+* S}
    (h : sends f v w) (m : ℕ) : f (square v m).det = (square w m).det := by
  rw [RingHom.map_det,RingHom.mapMatrix_apply,square_map h]

theorem lift_det {f : O →+* S} {w : Ten → S × S} (h : sends f integralSite w)
    {m : ℕ} (d : (square w m).det ≠ 0) (e : FieldOfDefinition →+* K) :
    (square (site (point e)) m).det ≠ 0 := by
  have u := det_map (sites_map modelPoint loc) m
  rw [loc_model] at u
  exact reduced_ne f e (det_map h m) ((det_map sites_real m).trans u.symm)
    (det_map (sites_map modelPoint e) m) d

def passes (m : ℕ) : Bool :=
  pivots (dim m) (List.ofFn (square (digits (ZMod 13)) m).row)

theorem unit_test {m : ℕ} (h : passes m) :
    IsUnit (square integralSite m).det := by
  apply is_unit
  rw [det_map mod13]
  exact pivots_det h

def testMask (m : ℕ) : Bool := deg m == 0 || exception m || passes m

end
end EPI.Incidence.Coble
