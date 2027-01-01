import EPI.RuledEquivalence

/-! The two sample coordinates give dimensions on the original ruling,
before the (13.5) degree reduction. -/
namespace EPI.Roster.Transform
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Polynomial Module
open EPIShared.ActualAtSitesMatrix BiranII
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]

theorem phi_unit (e : Contact) : phi (coords K) e ≠ 0 :=
  pow_ne_zero _ ((coords_regular K).nonzero e)

def standardRuled (d m : ℤ) := ruledStrip (coords K) (phi (coords K)) d m
def translatedRuled (d m : ℤ) := ruledStrip (plus (coords K)) (phi (coords K)) d m

abbrev large := ruled (coords K) (phi (coords K)) 118 2221 228 0

def twiceEquiv : large K ≃ₗ[K] standard K 13326 4214 :=
  stripEquiv (coords_regular K) (phi_unit K) (d := 13326) (m := 4214)
    (by unfold Strip;decide +kernel)

theorem large_dimension : finrank K (large K) = 1078 :=
  (twiceEquiv K).finrank_eq.trans (twice_dimension K)

theorem large_count :
    Fintype.card (Col 118 2221) = 264418 ∧
    finrank K (standardRuled K 13326 4214) = (χ 13326 4214).toNat := by
  refine ⟨by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin],?_⟩
  exact large_dimension K

theorem large_eqns (v : Col 118 2221 → K) :
    v ∈ large K ↔
      (∀ e, X^228 ∣ arc (coords K e) (encode v)) ∧
      ∀ g i, normalized (coords K) (phi (coords K)) v 228 0 (g,i,false) =
        normalized (coords K) (phi (coords K)) v 228 0 (g,i,true) :=
  ruled_iff _ _ _

theorem translated_dimension {d m : ℤ} (a : Strip d m) (hh : h d m = 0) :
    finrank K (translatedRuled K d m) ≤ (χ d m).toNat :=
  (stripEquiv (shifted_regular K) (phi_unit K) a).finrank_eq.le.trans (translated_bound K a hh)

theorem exact_of_ruled_twice
    (compare : genericDim (fun _ : Fin 10 => 4214) 13327 ≤ finrank K (large K)) :
    genericExact K (fun _ : Fin 10 => 4214) 13327 :=
  exact_of_bound K (D := 13326) compare (large_count K).2.le

theorem exact_of_ruled_zero {D m : ℕ} (a : Strip D m) (hh : h D m = 0)
    (compare : genericDim (fun _ : Fin 10 => m) (D+1) ≤
      finrank K (translatedRuled K D m)) :
    genericExact K (fun _ : Fin 10 => m) (D+1) :=
  exact_of_bound K compare (translated_dimension K a hh)

end
end EPI.Roster.Transform
