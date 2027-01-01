import EPIPaperIExceptionalSymbols
import EPIPaperIRegularChartReflection

/-! To recognize a symbol it suffices to check injectivity on a single
open chart of the central divisor. -/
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

def detects : Prop :=
  ∃ i, IsLeftRegular ((L.X i).red (P.u i)) ∧
    ∀ r, (L.X i).red (P.φ i r) = 0 → r ∈ baseCurve X T

variable {S : Type u} [CommRing S] [IsDomain R] [IsDomain S] {ρ : R →+* S}

theorem detect_at (src : Parameter ρ T) (hx : ρ X ≠ 0) (hq : 0 < q)
    (i : C.chart) (reg : IsLeftRegular ((L.X i).red (P.u i)))
    (faithful : ∀ r, (L.X i).red (P.φ i r) = 0 → r ∈ baseCurve X T)
    (h : F ∈ initialWeightIdeal X T q w)
    (higher : P.φ i F ∈ initialWeightIdeal (L.X i).x (L.X i).t q (w+1)) :
    F ∈ initialWeightIdeal X T q (w+1) := by
  let A : WeightChart (R ⧸ baseCurve X T) :=
    { total := R, fibre := S, x := X, t := T, ρ := ρ, param := src, nonzero := hx,
      identify := RingEquiv.refl _ }
  let B := L.X i
  let π := B.red.comp (P.φ i)
  have zero (u : B.total) (hu : u ∈ baseCurve B.x B.t) : B.red u = 0 :=
    (map_eq_zero_iff _ B.identify.injective).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hu)
  have ker : baseCurve X T ≤ RingHom.ker π := by
    rw [baseCurve,Ideal.span_le]
    rintro s (hs|k)
    · subst s
      change B.red (P.φ i X) = 0
      rw [P.eq]
      apply zero
      have ht : B.t ∈ baseCurve B.x B.t := Ideal.subset_span (by simp)
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp [B])))
        (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ ht _ hq))
    · have : s = T := k
      rw [this]
      change B.red (P.φ i T) = 0
      rw [P.base]
      exact zero _ (Ideal.subset_span (by simp [B]))
  let ψ := Ideal.Quotient.lift (baseCurve X T) π ker
  have inj : Function.Injective ψ := by
    apply (injective_iff_map_eq_zero ψ).mpr
    intro s hs
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective s
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (faithful r hs)
  let E : A.Over B ψ q := ⟨P.φ i,P.base i,P.u i,P.z i,P.eq i,fun _ => rfl⟩
  exact WeightChart.reflect_weight E hq inj reg h higher

theorem detect (src : Parameter ρ T) (hx : ρ X ≠ 0) (j : P.detects)
    (hq : 0 < q) (h : F ∈ allowed X Y T q p a b w) (d : P.divides F g w)
    (fits : L.fits P.y p a b w) (van : C.space (w/q) = ⊥) :
    F ∈ initialWeightIdeal X T q (w+1) := by
  obtain ⟨i,reg,faithful⟩ := j
  exact P.detect_at src hx hq i reg faithful (allowed_le _ _ _ _ _ _ _ _ h)
    (P.pulled_higher hq h d fits van i)

end Pullback

end Total

end FlagAtlas
end
end EPI.Incidence.Coble.TwoWeights
