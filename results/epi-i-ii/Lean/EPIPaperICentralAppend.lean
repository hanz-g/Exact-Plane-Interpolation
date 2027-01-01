import EPICentralLinkedInequality

/-! The predecessor embeds by adjoining a zero coefficient. This is intrinsic to the central equations and does not require a moving pencil. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals


attribute [local instance 2100] Field.toCommRing
open MvPolynomial hiding X C constantCoeff
variable {d n j m : ℕ}

open PlaneBlowup
variable {A : Div}

open EPI.Incidence.Coble.Germ EPI.Incidence.Coble.Cusp

namespace CentralJets
open MarkedCharts
variable {B T : Div} {z z' : TestRow A → K}

variable {H : Germ.Chart} {k : Ten × Fin 2} {M : Columns K}
  {W : Variables → PowerSeries K} {F : Coker v fast} {G : Coker v slow}


variable (Z : Actual v A f) (D : Div) (s : Bin K) (w : TestRow A → K) (q p a c : ℕ)

theorem append_local (l : Ten) (i : Fin 2) (t : Bin K) (e : t = chartEq v A f l i)
    (h : Bin K) (x : Fin (m+1) → Coord f) :
    appendZero x ∈ localTest Z D l i t e h (m+1) ↔ x ∈ localTest Z D l i t e h m := by
  have g : trace Z l i t e ∘ appendZero x = appendZero (trace Z l i t e ∘ x) :=
    appendZero_apply (trace Z l i t e).toRingHom x
  simp only [localTest,Submodule.mem_comap,Submodule.restrictScalars_mem,shiftMap,
    LinearMap.coe_mk,AddHom.coe_mk,g,shift_append,append_filtered]

theorem append_space (x : Fin (m+1) → Coord f) :
    appendZero x ∈ space Z D s w q p a c (m+1) ↔ x ∈ space Z D s w q p a c m := by
  simp only [space,Submodule.mem_inf,append_bounded,Submodule.restrictScalars_mem,
    append_filtered,charts,Submodule.mem_iInf,append_local]

def previous (m : ℕ) : space Z D s w q p a c m →ₗ[K] space Z D s w q p a c (m+1) where
  toFun x := ⟨appendZero x.val,(append_space Z D s w q p a c _).mpr x.property⟩
  map_add' _ _ := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [appendZero]
  map_smul' _ _ := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [appendZero]

theorem previous_injective (m : ℕ) : Function.Injective (previous Z D s w q p a c m) :=
  fun _ _ h => Subtype.ext (appendZero_injective (congrArg Subtype.val h))

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
