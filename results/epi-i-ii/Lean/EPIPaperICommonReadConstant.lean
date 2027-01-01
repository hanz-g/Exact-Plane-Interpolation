import EPIPaperICommonSymmetricRank

/-! The zeroth auxiliary twist tests constants. It forces scalar compatibility without putting a new condition on the atlas. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) {D T A B : Div} {x y : coeffRing K} {q p a c w : ℕ}

open CentralJets Cusp Germ MarkedCharts

attribute [local instance 2100] Field.toCommRing
variable {v : Ten → K × K} {W : Variables → PowerSeries K} {f s : Bin K}
  {r : TestRow fast → K} {l : TestRow slow → K}

open EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
variable {H : Germ.Chart} {k : Ten × Fin 2} {J : Columns K}
variable {U : Coker v fast} {V : Coker v slow}

open EPI.ActualNormalConnecting
open BinaryFrame (OnDivisor Wspace LineFrame target obey along)
attribute [local instance] overClosed
open EPI.PolynomialJet
variable {i : Function.Injective v} {C : Realized K (strict v A)} {B₀ : Realized K (strict v B)}
  {σ : TestRow A → K} {Y : Actual v A f}



theorem plane_one (i : Function.Injective v) :
    ∃ t : Γ(strict v 0,⊤), (planeEquiv i 0 t).val = 1 := by
  have h : (1 : Bin K) ∈ sections v 0 := by
    refine mem_sections.mpr ⟨by simp,fun j => ?_⟩
    change (1 : Bin K) ∈ markedIdeal (v j) ^ (0 : ℕ)
    rw [pow_zero,Ideal.one_eq_top]
    trivial
  refine ⟨(planeEquiv i 0).symm ⟨1,h⟩,?_⟩
  rw [LinearEquiv.apply_symm_apply]

theorem PlaneAtlas.scalar (F : PlaneAtlas i C B₀ Y D 0 s σ) :
    BinaryFrame.BaseLinear F.chart := by
  obtain ⟨t,k⟩ := plane_one i
  have e := F.compare t
  rw [k,map_one,map_one] at e
  intro y x
  have h := F.compare (y • t)
  rw [_root_.map_smul,_root_.map_smul,Submodule.coe_smul_of_tower,k,_root_.map_smul] at h
  change F.residual.read (baseRingToGlobalSections K C.ideal.subscheme y •
    along C (strict v 0) t) = _ at h
  rw [BinaryFrame.LineFrame.read_smul,e,mul_one,map_one] at h
  rw [h,←map_mul,smul_mul_assoc,one_mul]

end
end EPI.Incidence.Coble.TwoWeights.Disk
