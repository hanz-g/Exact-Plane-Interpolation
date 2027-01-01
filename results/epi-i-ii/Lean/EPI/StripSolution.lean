import EPI.HeightZeroSolution

/-! The polynomial solution space of I §13.2, instantiated with the strip
parameters and the two normalization coordinates from §13.6. This is the
target of the geometric comparison in Proposition 13.2. -/
namespace EPI.Roster.Rect
open EPI.Sextic EPI.Sextic.Sample Matrix Module LinearMap
open EPIShared.ActualAtSitesMatrix BiranII
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
variable {K : Type*} [Field K] {d m : ℤ}

def limit (d m : ℤ) := (min (h d m) (t d m / 2)).toNat

def stripSystem (A Φ : Contact → K) (d m : ℤ) :=
  system A Φ (h d m).toNat (p d m).toNat (u d m) (limit d m) (remainder d m).toNat

theorem signed_degree (a : Strip d m) :
    ((h d m).toNat : ℤ) + 2*(p d m).toNat = 20*u d m + 6*(remainder d m).toNat := by
  have r₀ := a.r_pos
  have r₁ := a.r₂_pos
  have e := (parameters d m).2.2.1
  have z := (divisions d m).2.2.2.2.2.2.1
  have hz : 0 ≤ h d m := by unfold h s;omega
  have hw : 0 ≤ remainder d m := (divisions d m).2.2.2.1
  omega

theorem strip_iff (A Φ : Contact → K) (sep : Function.Injective (fun e => -A e))
    (a : Strip d m) (w : Pieces K (p d m).toNat) :
    w ∈ stripSystem A Φ d m ↔
      satisfies A Φ (h d m).toNat (u d m) (limit d m) (remainder d m).toNat w :=
  system_iff sep (signed_degree a) w

variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]

theorem coords_separated : Function.Injective (fun e => -coords K e) :=
  point_separated (embed K) (embed_injective K)

def standard (d m : ℤ) := stripSystem (coords K) (phi (coords K)) d m
def translated (d m : ℤ) := stripSystem (plus (coords K)) (phi (coords K)) d m

theorem translated_bound (a : Strip d m) (hh : h d m = 0) :
    finrank K (translated K d m) ≤ (χ d m).toNat := by
  have e : limit d m = 0 := by rw [limit,(zero_height a hh).2.1];rfl
  rw [translated,stripSystem,e,hh,Int.toNat_zero]
  exact zero_dimension K a hh

theorem twice_dimension : finrank K (standard K 13326 4214) = 1078 := by
  change finrank K (system (coords K) (phi (coords K)) 118 21 (↑(8 : ℕ)) 114 0) = 1078
  rw [system_zero,solution_dimension (coords_separated K)]
  exact (twice_rank K).2

theorem twice_solves (w : Pieces K 21) :
    w ∈ standard K 13326 4214 ↔ satisfies (coords K) (phi (coords K)) 118 8 114 0 w :=
  strip_iff _ _ (coords_separated K) (d := 13326) (m := 4214) (by unfold Strip; decide +kernel) w

theorem exact_of_solution_twice
    (compare : genericDim (fun _ : Fin 10 => 4214) 13327 ≤ finrank K (standard K 13326 4214)) :
    genericExact K (fun _ : Fin 10 => 4214) 13327 :=
  exact_of_bound K (D := 13326) compare (by rw [twice_dimension];decide)

theorem exact_of_solution_zero {D m : ℕ} (a : Strip D m) (hh : h D m = 0)
    (compare : genericDim (fun _ : Fin 10 => m) (D+1) ≤ finrank K (translated K D m)) :
    genericExact K (fun _ : Fin 10 => m) (D+1) :=
  exact_of_bound K compare (translated_bound K a hh)

end
end EPI.Roster.Rect
