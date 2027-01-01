import EPIPaperIAssembledSymbols
import EPIPaperITruncatedExceptionalDivision

/-! The equations on one affine source pull back to a covering by
strict-transform charts. The exceptional factors are transition data
independent of the section to be tested. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
universe u v w

variable {K : Type u} [Field K]
namespace FlagAtlas
variable (C : FlagAtlas K) {q p a b w : ℕ}

namespace Total
variable {C} {R : Type u} [CommRing R]
variable (L : C.Total q) (X Y T : R)

structure Pullback where
  φ : ∀ i, R →+* (L.X i).total
  base : ∀ i, φ i T = (L.X i).t
  u : ∀ i, (L.X i).total
  z : ∀ i, (L.X i).total
  eq : ∀ i, φ i X = u i * (L.X i).x + (L.X i).t^q * z i
  y : ∀ i, (L.X i).total
  other : ∀ i, (L.X i).red (y i) ∣ (L.X i).red (φ i Y)
  d : ∀ i, (L.X i).total
  regular : ∀ i r, (L.X i).ρ (L.X i).x ∣ (L.X i).ρ (d i) * r →
    (L.X i).ρ (L.X i).x ∣ r
  away : ∀ i, IsCoprime ((L.X i).red (y i)) ((L.X i).red (d i))
  same : ∀ e F, (L.src e).φ (φ (C.fromChart e) F) = (L.dst e).φ (φ (C.toChart e) F)
  line : ∀ e, (L.dst e).φ (d (C.toChart e)) = (L.src e).φ (d (C.fromChart e)) * L.D e
  ne : ∀ e, (L.Y e).ρ ((L.src e).φ (d (C.fromChart e))) ≠ 0

namespace Pullback
variable {L X Y T} (P : L.Pullback X Y T)
variable {F : R} {g : ∀ i, (L.X i).total}

def divides (F : R) (g : ∀ i, (L.X i).total) (w : ℕ) : Prop :=
  ∀ i, (L.X i).t^(w+1) ∣ P.φ i F - P.d i * g i

theorem descends (h : P.divides F g w) : L.coherent g w := by
  intro e
  apply weight_of_power
  have l := map_dvd (L.src e).φ (h (C.fromChart e))
  have r := map_dvd (L.dst e).φ (h (C.toChart e))
  rw [map_pow,(L.src e).base,map_sub,map_mul,P.same] at l
  rw [map_pow,(L.dst e).base,map_sub,map_mul] at r
  exact (L.Y e).param.match_division (P.ne e) (P.line e) l r

end Pullback

end Total

end FlagAtlas
end
end EPI.Incidence.Coble.TwoWeights
