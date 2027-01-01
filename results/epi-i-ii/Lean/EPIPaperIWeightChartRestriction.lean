import EPIPaperITransformJetProfiles

/-! A chart of the divisor on a one-parameter total space. The ring S
is identified with the actual quotient by the two equations. On a
restriction the ambient function is allowed to acquire a line factor. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
universe u v w

structure WeightChart (S : Type u) [CommRing S] where
  total : Type u
  fibre : Type u
  [ringT : CommRing total]
  [ringF : CommRing fibre]
  [domT : IsDomain total]
  [domF : IsDomain fibre]
  x : total
  t : total
  ρ : total →+* fibre
  param : Parameter ρ t
  nonzero : ρ x ≠ 0
  identify : (total ⧸ baseCurve x t) ≃+* S

attribute [instance] WeightChart.ringT WeightChart.ringF WeightChart.domT WeightChart.domF

namespace WeightChart
variable {S T : Type u} [CommRing S] [CommRing T]
variable (X : WeightChart S) (Y : WeightChart T) {q p a b w : ℕ}

def red : X.total →+* S :=
  X.identify.toRingHom.comp (Ideal.Quotient.mk (baseCurve X.x X.t))

def read (hq : 0 < q) {g : X.total} (h : g ∈ initialWeightIdeal X.x X.t q w) :
    Fin (w/q+1) → S :=
  X.identify ∘ X.param.coordinates X.nonzero w hq (classOf h)

theorem read_zero (hq : 0 < q) {g : X.total} (h : g ∈ initialWeightIdeal X.x X.t q w) :
    X.read hq h = 0 ↔ g ∈ initialWeightIdeal X.x X.t q (w+1) := by
  have eq : X.read hq h = 0 ↔ X.param.coordinates X.nonzero w hq (classOf h) = 0 := by
    simp only [read,funext_iff,Function.comp_apply,Pi.zero_apply,map_eq_zero_iff _ X.identify.injective]
  rw [eq,map_eq_zero_iff _ (X.param.coordinates X.nonzero w hq).injective,Subtype.ext_iff]
  exact (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl

theorem read_flag (hq : 0 < q) {g : X.total} (h : g ∈ initialWeightIdeal X.x X.t q w)
    (y : X.total) (p a b : ℕ) :
    X.read hq h ∈ filtered (profileIdeals (X.red y) q p a b) (w/q) ↔
      g ∈ allowed X.x y X.t q p a b w := by
  rw [X.param.allowed_iff X.nonzero hq h]
  apply forall_congr'
  intro i
  rw [profileIdeals,Ideal.mem_span_singleton]
  change (X.identify _ ^ _) ∣ X.identify _ ↔ _
  rw [← map_pow]
  constructor
  · intro e
    simpa only [RingEquiv.symm_apply_apply] using (map_dvd X.identify.symm e)
  · exact map_dvd X.identify

structure Over (ψ : S →+* T) (q : ℕ) where
  φ : X.total →+* Y.total
  base : φ X.t = Y.t
  u : Y.total
  z : Y.total
  eq : φ X.x = u*Y.x + Y.t^q*z
  residue : ∀ r, Y.red (φ r) = ψ (X.red r)

variable {X Y} {ψ : S →+* T}

theorem transition (E : X.Over Y ψ q) (hq : 0 < q)
    {F : X.total} {g d : Y.total} (f : E.φ F = d*g)
    (h : F ∈ initialWeightIdeal X.x X.t q w) (hg : g ∈ initialWeightIdeal Y.x Y.t q w)
    (j : Fin (w/q+1)) :
    Y.red d * Y.read hq hg j = shift (Y.red E.u) (Y.red E.z) (ψ ∘ X.read hq h) j := by
  obtain ⟨v,hv⟩ := grClass_onto X.x X.t w hq (classOf h)
  have l := chart_read Y.param Y.nonzero E.φ E.base E.eq f hq h hg v hv.symm
  have e : ψ ∘ X.read hq h = Y.red ∘ E.φ ∘ v := by
    unfold read
    rw [← hv,X.param.coordinates_read]
    exact funext fun i => (E.residue (v i)).symm
  rw [e,← map_shift]
  have r := congrArg Y.identify (congrFun l j)
  rw [Pi.smul_apply] at r
  change Y.identify (Ideal.Quotient.mk (baseCurve Y.x Y.t) d * _) = _ at r
  rw [map_mul] at r
  exact r

end WeightChart
end
end EPI.Incidence.Coble.TwoWeights
