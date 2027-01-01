import BiranIITauRees
import BiranIILocalizedPower

/-! Equality of ideals: simultaneous pullback to the powers of the exceptional
ideal on all TauCeti blow-up charts cuts out precisely the ordinary power
of a rational point ideal on a standard smooth surface. -/
namespace BiranII
noncomputable section
universe u
variable {A : Type u} [CommRing A]

def tauOrderIdeal (I : Ideal A) (n : ℕ) : Ideal A :=
  ⨅ (f : A) (_ : f ∈ I),
    let B := I.affineBlowup f (Localization.Away f)
    Ideal.comap (algebraMap A B) (I.map (algebraMap A B) ^ n)

theorem mem_tauOrderIdeal (I : Ideal A) (n : ℕ) (a : A) :
    a ∈ tauOrderIdeal I n ↔ ∀ f ∈ I,
      let B := I.affineBlowup f (Localization.Away f)
      algebraMap A B a ∈ (I ^ n).map (algebraMap A B) := by
  simp only [tauOrderIdeal,Ideal.mem_iInf,Ideal.mem_comap,Ideal.map_pow]

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] [Algebra K A]
  [IsDomain A] [Algebra.FiniteType K A]
  [Algebra.IsStandardSmoothOfRelativeDimension 2 K A]

theorem tau_order_eq (p : A →ₐ[K] K) (n : ℕ) :
    tauOrderIdeal (atPoint p) n = atPoint p ^ n := by
  ext a
  rw [mem_tauOrderIdeal]
  constructor
  · intro h
    apply (localized_power_criterion (FractionRing A) p n a).mp
    intro f hi hf
    have t := h f hi
    rw [tau_chart_eq (Localization.Away f) (FractionRing A) hf hi] at t
    exact t
  · intro ha f _
    exact Ideal.mem_map_of_mem _ ha

end
end BiranII
