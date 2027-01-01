import EPIMarkedChartOverlapLift

/-! Detecting both chart conditions with one chart for any pair
of errors compatible up to an exceptional multiple. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open MvPolynomial
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam
open EPIPaperI.ActualInitialWeightIdeals
universe u v w
variable {K : Type u} [Field K] {B : Type w} [CommRing B]

open PlaneBlowup


attribute [local instance 2100] Field.toCommRing
open MarkedCharts
namespace CentralJets
variable {v : Ten → K × K} {A : Div} {f : Bin K} {n m : ℕ}
  (U : Actual v A f) (l : Ten)

def Compatible (d : ℕ) (a b : Bin K) : Prop :=
  ∀ {S : Type u} [CommRing S] {φ ψ : Bin K →+* S}, ChartOverlap φ ψ →
    ψ (X 0)^d ∣ ψ b - φ a

def testShift (i : Fin 2) (t : Bin K) (e : t = chartEq v A f l i) (g : Bin K) (m : ℕ) :=
  shiftMap (trace U l i t e) (res t (X 0 ^ ordersOf A l)) (res t g) m

variable {g₀ g₁ : Bin K}

theorem second_modulo (h : Avoids v A f l) (k : Compatible (ordersOf A l) g₀ g₁)
    (u : Fin (m+1) → Coord f)
    (t : ∀ j, res _ (X 0 ^ n) ∣ testShift U l 0 _ rfl g₀ m u j)
    {S : Type u} [CommRing S] (π : Coord (chartEq v A f l 1) →+* S)
    (hz : π (res _ (X 0 ^ n)) = 0) :
    ∀ j, π (testShift U l 1 _ rfl g₁ m u j) = 0 := by
  obtain ⟨ρ,e,o⟩ := overlap_lift U l h π hz
  let φ := ρ.comp (localMap v A f l 0)
  let ψ := π.comp (localMap v A f l 1)
  let d := ordersOf A l
  let r := res (chartEq v A f l 0) (X 0 ^ d)
  let s := res (chartEq v A f l 1) (X 0 ^ d)
  let z := res (chartEq v A f l 0) g₀
  let w := res (chartEq v A f l 1) g₁
  have a : ρ r * φ (X 1) ^ d = π s := by
    change φ (X 0 ^ d) * φ (X 1)^d = ψ (X 0 ^ d)
    rw [map_pow,map_pow,← mul_pow]
    have g : φ (X 0) = ψ (X 0) * ψ (X 1) := o.radius
    rw [g,mul_assoc,mul_comm (ψ (X 1)),show φ (X 1) * ψ (X 1) = 1 from o.inverse,mul_one]
  have ke : ρ r ∣ π w - ρ z := by
    refine dvd_trans (show ρ r ∣ π s from ⟨_,a.symm⟩) ?_
    change ψ (X 0 ^ d) ∣ _
    rw [map_pow]
    exact k o
  have g : ∀ j, ρ (shift r z (trace U l 0 _ rfl ∘ u) j) = 0 := by
    intro j
    obtain ⟨c,hc⟩ := t j
    change ρ (testShift U l 0 _ rfl g₀ m u j) = 0
    rw [hc,map_mul,e,zero_mul]
  have y := shift_transport ρ g (φ (X 1)^d) a ke
  have b' : ρ ∘ (trace U l 0 _ rfl ∘ u) = π ∘ (trace U l 1 _ rfl ∘ u) :=
    funext fun j => trace_agrees U l o (u j)
  rw [b'] at y
  intro j
  exact (map_shift π s w (trace U l 1 _ rfl ∘ u) j).trans (y j)

theorem dvd_of_vanish {S : Type u} [CommRing S] {a b : S}
    (h : ∀ {T : Type u} [CommRing T] (π : S →+* T), π a = 0 → π b = 0) : a ∣ b := by
  let I := Ideal.span ({a} : Set S)
  have e := h (Ideal.Quotient.mk I)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e)

theorem detect {t₀ t₁ : Bin K} (e₀ : t₀ = chartEq v A f l 0) (e₁ : t₁ = chartEq v A f l 1)
    (h : Avoids v A f l) (k : Compatible (ordersOf A l) g₀ g₁)
    (u : Fin (m+1) → Coord f)
    (t : ∀ j, res t₀ (X 0 ^ n) ∣ testShift U l 0 t₀ e₀ g₀ m u j) :
    ∀ j, res t₁ (X 0 ^ n) ∣ testShift U l 1 t₁ e₁ g₁ m u j := by
  subst t₀ t₁
  intro j
  refine dvd_of_vanish ?_
  intro T inst π hz
  exact second_modulo U l h k u t π hz j

end CentralJets

namespace MarkedCharts
variable {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K} {D : Div}
  {x : coeffRing K} {q n m : ℕ}
variable (M : MarkedCharts v b D x q) (l : Ten)



def Misses (b : Ten → PowerSeries K × PowerSeries K) (D : Div) (x : coeffRing K)
    (l : Ten) : Prop :=
  IsUnit (constantCoeff (fibre K (localEq b D x l 1)))

theorem second_chart (h : Misses b D x l) (u : Fin (m+1) → Coord (fibre K x))
    (t : ∀ j, axis b D x l 0 n ∣ M.transfer l 0 m u j) :
    ∀ j, axis b D x l 1 n ∣ M.transfer l 1 m u j := by
  rw [Misses,localEq,reduced_strict M.central] at h
  exact CentralJets.detect M.curve l (reduced_strict M.central _ _ _ _)
    (reduced_strict M.central _ _ _ _) h
    (g₀ := fibre K (M.error l 0)) (g₁ := fibre K (M.error l 1))
    (fun o => o.error_difference M l) u t

theorem mem_cut_one {G : Div} {y : coeffRing K} {p a c : ℕ}
    (h : ∀ i, Misses b D x i) {u : Fin (m+1) → Coord (fibre K x)} :
    u ∈ M.cut G y p a c m ↔
      (u ∈ boundedFamily (fibre K x) G.1.toNat x.totalDegree m ∧
        u ∈ filtered (profileIdeals (res (fibre K x) (fibre K y)) q p a c) m) ∧
      ∀ i j, axis b D x i 0 (ordersOf G i) ∣ M.transfer i 0 m u j := by
  rw [mem_cut]
  refine and_congr_right fun _ => ⟨fun e i => e i 0,fun e i j => ?_⟩
  fin_cases j
  · exact e i
  · exact M.second_chart i (h i) u (e i)

end MarkedCharts
end
end EPI.Incidence.Coble.TwoWeights
