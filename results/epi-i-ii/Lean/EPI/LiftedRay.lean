import EPI.RectangleConstant
import EPI.NegativeTwist
import EPI.DoubleRay

/-! The chosen characteristic-zero specialization and its ranks.
The geometric comparison remains explicit, separately for each family. -/
namespace EPI.Roster
open EPI.Sextic EPI.Sextic.Sample Matrix Module LinearMap
open EPIShared.ActualAtSitesMatrix BiranII
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]

def coords := embed K ∘ point

theorem plus_clean : (∀ e, plus (reduce ∘ point) e ≠ 0) ∧
    Function.Injective (fun e => plus (reduce ∘ point) e ^ 2) := by
  have a : ∀ e, plus (reduce ∘ point) e ≠ 0 := by
    simp only [plus,Function.comp_apply,reduce_point]
    decide +kernel
  have b : ∀ e f, plus (reduce ∘ point) e ^ 2 = plus (reduce ∘ point) f ^ 2 → e = f := by
    simp only [plus,Function.comp_apply,reduce_point]
    decide +kernel
  exact ⟨a,fun _ _ h => b _ _ h⟩

theorem map_plus_point {T : Type*} [Field T] (φ : O →+* T) (e : Contact) :
    plus (φ ∘ point) e = φ (plus point e) := by simp [plus]

theorem plus_lifted : (∀ e, plus (coords K) e ≠ 0) ∧
    Function.Injective (fun e => plus (coords K) e ^ 2) := by
  unfold coords
  constructor
  · intro e
    rw [map_plus_point]
    exact ((unit_iff.mpr (by rw [← map_plus_point];exact plus_clean.1 e)).map (embed K)).ne_zero
  intro e f h
  simp only [map_plus_point,← map_pow] at h
  apply plus_clean.2
  simp only [map_plus_point,← map_pow,embed_injective K h]

theorem short_sample {d m : ℤ} (a : Strip d m) (hh : h d m = 0) :
    finrank K (ker (atHeightZero (coords K) d m).mulVecLin) ≤ (χ d m).toNat :=
  height_zero_twisted (embed K) (embed_injective K) a hh

abbrev twice := Rect.matrix (coords K) 118 21 8 114

theorem twice_rank :
    (twice K).rank = 1540 ∧ finrank K (ker (twice K).mulVecLin) = 1078 :=
  Rect.lifted_count (embed K) (embed_injective K) five rows2 (by decide)

theorem twice_bound : finrank K (ker (twice K).mulVecLin) = (χ 13326 4214).toNat := by
  rw [(twice_rank K).2]
  decide

theorem exact_of_twice (compare : genericDim (fun _ : Fin 10 => 4214) 13327 ≤
    finrank K (ker (twice K).mulVecLin)) :
    genericExact K (fun _ : Fin 10 => 4214) 13327 :=
  exact_of_bound K (D := 13326) compare (twice_bound K).le

theorem exact_of_short {D m : ℕ} (a : Strip D m) (hh : h D m = 0)
    (compare : genericDim (fun _ : Fin 10 => m) (D+1) ≤
      finrank K (ker (atHeightZero (coords K) D m).mulVecLin)) :
    genericExact K (fun _ : Fin 10 => m) (D+1) :=
  exact_of_bound K compare (short_sample K a hh)

end
end EPI.Roster
