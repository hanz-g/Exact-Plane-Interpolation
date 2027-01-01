import EPI.CobleNodes

/-! Both entries of every corrected affine point are derived from the Hensel solution. One table gives both the mod 13 and the mod 169 coordinates. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

abbrev k₂ := Quad (ZMod (13^2))
abbrev second : O →+* k₂ := change (PadicInt.toZModPow 2)

theorem precision : second ∘ solution = seed (ZMod (13^2)) := by
  rw [← seed_map (PadicInt.toZModPow 2)]
  funext i
  have a := congrFun (accuracy.trans seed_high.symm) i
  have h := (twenty _).mp ((map_sub _ _ _).trans (sub_eq_zero.mpr a))
  have t : Modulus ((13:O)^2) second := by
    simpa only [map_pow,map_ofNat,map_natCast,Nat.cast_ofNat] using (reductions (p:=13) 2).quad
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans ((t _).mpr
    (dvd_trans (pow_dvd_pow _ (by decide : 2 ≤ 20)) h)))

def digits (R : Type*) [CommRing R] : Fin 10 → Quad R × Quad R :=
  ![(entry 0 0,entry 0 0), (entry 131 0,entry 152 0),
    (entry 157 148,entry 3 120), (entry 157 21,entry 3 49),
    (entry 124 94,entry 17 96), (entry 111 135,entry 54 25),
    (entry 111 34,entry 54 144), (entry 124 75,entry 17 73),
    (entry 153 2,entry 108 113), (entry 153 167,entry 108 56)]

variable {R S : Type*} [CommRing R] [CommRing S]

def sends (f : R →+* S) (v : Fin 10 → R × R) (w : Fin 10 → S × S) :=
  ∀ i, f (v i).1 = (w i).1 ∧ f (v i).2 = (w i).2

def valid (x : Point R) (v : Fin 10 → R × R) :=
  ∀ i, (v i).1 * pointOn x i 0 = pointOn x i 1 ∧ (v i).2 * pointOn x i 0 = pointOn x i 2

theorem sends_of_valid (f : O →+* S) {v : Fin 10 → S × S}
    (h : valid (f ∘ solution) v) : sends f integralSite v := by
  intro i
  obtain ⟨a,b⟩ := integral_eq i
  have p := congrArg f a
  have q := congrArg f b
  rw [map_mul,point_map,point_map] at p q
  have t := (unit i).map f
  rw [point_map] at t
  exact ⟨t.mul_left_inj.mp (p.trans (h i).1.symm),t.mul_left_inj.mp (q.trans (h i).2.symm)⟩

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

theorem mod13 : sends red integralSite (digits (ZMod 13)) := by
  apply sends_of_valid
  rw [residue]
  unfold valid
  decide +kernel

theorem mod169 : sends second integralSite (digits (ZMod (13^2))) := by
  apply sends_of_valid
  rw [precision]
  unfold valid
  decide +kernel

end
end EPI.Incidence.Coble
