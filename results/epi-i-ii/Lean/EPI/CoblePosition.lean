import EPI.CobleSpecial

/-! Every ordered triple of distinct lifted marks is a projective basis. The corrected residue coordinates suffice even for the three exceptional triples. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

variable {R S K : Type*} [CommRing R] [CommRing S] [Field K]

def area (v : Ten → R × R) (i j l : Ten) :=
  ((v j).1-(v i).1)*((v l).2-(v i).2) - ((v j).2-(v i).2)*((v l).1-(v i).1)

theorem area_map {v : Ten → R × R} {w : Ten → S × S} {f : R →+* S}
    (h : sends f v w) (i j l : Ten) : f (area v i j l) = area w i j l := by
  simp only [area,map_sub,map_mul,(h _).1,(h _).2]

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem area_mod : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
    area (digits (ZMod (13^2))) i j l ≠ 0 := by decide +kernel

theorem area_ne (e : FieldOfDefinition →+* K) {i j l : Ten} (a : i ≠ j)
    (b : i ≠ l) (c : j ≠ l) : area (site (point e)) i j l ≠ 0 := by
  have t := area_map (sites_map modelPoint loc) i j l
  rw [loc_model] at t
  exact reduced_ne second e (area_map mod169 i j l) ((area_map sites_real i j l).trans t.symm)
    (area_map (sites_map modelPoint e) i j l) (area_mod i j l a b c)

theorem homogeneous (e : FieldOfDefinition →+* K) (i : Ten) :
    Image.mark (point e) (ordered i) =
      pointOn (point e) i 0 • ![1,(site (point e) i).1,(site (point e) i).2] := by
  rw [← actual_node]
  funext j
  fin_cases j <;> simp [site,mul_div_cancel₀ _ (chart e i)]

theorem sites_injective [CharZero K] (e : FieldOfDefinition →+* K) :
    Function.Injective (site (point e)) := by
  intro i j h
  apply reordered.1
  apply Image.mark_injective (opens e) (point_solves e)
  rw [homogeneous,homogeneous,h]
  intro u v
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem no_three (e : FieldOfDefinition →+* K) {i j l : Ten} (a : i ≠ j)
    (b : i ≠ l) (c : j ≠ l) :
    determinant (Image.mark (point e) (ordered i)) (Image.mark (point e) (ordered j))
      (Image.mark (point e) (ordered l)) ≠ 0 := by
  have h := area_ne e a b c
  have g (s : Ten) : Image.mark (point e) (ordered s) =
      ![pointOn (point e) s 0,pointOn (point e) s 0 * (site (point e) s).1,
        pointOn (point e) s 0 * (site (point e) s).2] := by
    rw [homogeneous]
    funext u
    fin_cases u <;> simp
  rw [g,g,g,rows]
  convert mul_ne_zero (mul_ne_zero (mul_ne_zero (chart e i) (chart e j)) (chart e l)) h using 1
  unfold area
  ring

end
end EPI.Incidence.Coble
