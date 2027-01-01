import EPIPaperIExceptionalAtlas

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

namespace Pullback
variable {L X Y T} (P : L.Pullback X Y T)
variable {F : R} {g : ∀ i, (L.X i).total}

theorem allowed_on_charts (hq : 0 < q) (h : F ∈ allowed X Y T q p a b w)
    (d : P.divides F g w) (i : C.chart) :
    g i ∈ allowed (L.X i).x (P.y i) (L.X i).t q p a b w := by
  refine (L.X i).param.profile_mod (L.X i).nonzero (P.φ i) (P.base i) (P.eq i)
    ?_ (P.regular i) ?_ hq h (weight_of_power _ _ (d i))
  · have l := map_dvd (L.X i).identify.symm (P.other i)
    change (L.X i).identify.symm ((L.X i).identify _) ∣
      (L.X i).identify.symm ((L.X i).identify _) at l
    simpa only [RingEquiv.symm_apply_apply] using l
  · have l := (P.away i).map (L.X i).identify.symm.toRingHom
    change IsCoprime ((L.X i).identify.symm ((L.X i).identify _))
      ((L.X i).identify.symm ((L.X i).identify _)) at l
    simpa only [RingEquiv.symm_apply_apply] using l

theorem lift_symbol (hq : 0 < q) (h : F ∈ allowed X Y T q p a b w)
    (d : P.divides F g w) (fits : L.fits P.y p a b w) :
    (fun i => (L.X i).read hq (allowed_le _ _ _ _ _ _ _ _ (P.allowed_on_charts hq h d i))) ∈
      C.space (w/q) :=
  L.assembled hq (P.descends d) fits (P.allowed_on_charts hq h d)

theorem pulled_higher (hq : 0 < q) (h : F ∈ allowed X Y T q p a b w)
    (d : P.divides F g w) (fits : L.fits P.y p a b w) (van : C.space (w/q) = ⊥)
    (i : C.chart) : P.φ i F ∈ initialWeightIdeal (L.X i).x (L.X i).t q (w+1) := by
  have r := L.higher hq (P.descends d) fits (P.allowed_on_charts hq h d) van i
  have t := weight_of_power (L.X i).x q (d i)
  have z := Ideal.add_mem _ t (Ideal.mul_mem_left _ (P.d i) r)
  rw [sub_add_cancel] at z
  exact z

end Pullback

end Total

end FlagAtlas
end
end EPI.Incidence.Coble.TwoWeights
