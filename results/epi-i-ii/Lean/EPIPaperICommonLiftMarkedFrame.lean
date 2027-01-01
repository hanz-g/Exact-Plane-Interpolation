import EPIPaperICommonLiftOffSupport

/-! Frames of the genuine marked lines over any separated configuration, including dual numbers. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualIdealRegularFrame EPI.ActualOpenModuleFrame
open EPI.ActualNativePulledIdealGeneratorFrameBasis
open Hartogs BinaryFrame
open scoped AlgebraicGeometry
universe u
open ProjectiveMarks BlowCenter
open EPI.Incidence.Marked hiding X
open EPI.ActualNormalConnecting (bundle)
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
variable {R : Type u} [CommRing R] {b : Ten → R × R} (h : Separated (coordinates b))
  (a : Div)


theorem forget_mono (b : Ten → R × R) (a : Div) : Mono (forget b a) :=
  mono_include (bundle _ (pulled_frames (coordinates b) a.1.toNat)) _

theorem on_plain (W : Ten → Fin 2 → R) (p : Separated W) (n : Ten → ℕ) :
    down W ⁻¹ᵁ outside W ≤ (ExceptionalWeight.weight W n).support.compl := by
  rw [← plain_range W]
  rintro _ ⟨x,rfl⟩ hx
  have g : (ExceptionalWeight.weight W n).support.preimage (plain W).continuous = ⊥ := by
    rw [← Scheme.IdealSheafData.support_comap,ExceptionalWeight.away p n]
    rfl
  exact (show x ∉ (ExceptionalWeight.weight W n).support.preimage (plain W).continuous by
    rw [g];exact fun k => k) hx

include h in
theorem on_unmarked {U : (Surface (coordinates b)).Opens}
    (k : U ≤ down (coordinates b) ⁻¹ᵁ outside (coordinates b))
    (e : LineFrame (upstairs (coordinates b) a.1.toNat) U) :
    ∃ l : LineFrame (strict b a) U, (forget b a).app U l.section₀ = e.section₀ :=
  off_support (k.trans (on_plain _ h (ordersOf a))) e

open RadialChart (radius)
variable {j : Ten} (L : ProjectiveMarks.Window (coordinates b) j) (i : Fin 2)

theorem on_radius
    (e : LineFrame (upstairs (coordinates b) a.1.toNat) (locus (RadialChart.entry h L i)).val) :
    let g := RadialChart.entry h L i
    ∃ l : LineFrame (strict b a) (locus g).val,
      (forget b a).app (locus g).val l.section₀ =
        writeRing g (radius L i ^ ordersOf a j) • e.section₀ :=
  twisted_frame (ExceptionalWeight.cartier h (ordersOf a)) (locus _).property _
    (on_image (RadialChart.entry h L i) (x:=radius L i ^ ordersOf a j)
      (chart_weight h L i (ordersOf a))) e

end
end EPI.Incidence.Coble.TwoWeights.Lift
