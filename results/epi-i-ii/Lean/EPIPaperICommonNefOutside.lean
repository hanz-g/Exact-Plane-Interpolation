import EPIPaperICommonNefRealClass

/-! The same shifted systems witness failure of nefness immediately below the unit degree. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
variable {ι : Type*} [Fintype ι] {w : ι → ℝ}

open scoped Classical
variable [X.IsProjectiveOver K] [IsIntegral X] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]
    (P : Marks ι X) {I : X.IdealSheafData}

open Filter Topology EPI.Quartet.Asymptotic
variable {K P} {U : Set (ι → ℝ)} {r : ℝ}


theorem Standard.formula (h : Standard K P) (t : ℕ) (m : ι → ℕ) :
    form K P (system P t m) (r,w) = r*t - ∑ i, w i * m i := by
  have k := h.value (w:=w) t m
  unfold form
  unfold along at k
  rw [h.pair] at k ⊢
  simp only [Pi.zero_apply,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,
    Finset.sum_const_zero,sub_zero,Int.cast_natCast] at k ⊢
  linarith

theorem Standard.cone_lower (h : Standard K P)
    (u : ∀ i, 0 ≤ w i) (s : ∑ i, w i ^ 2 = 1) (z : (r,w) ∈ cone K P) :
    1 ≤ r := by
  by_contra! g
  obtain ⟨t,m⟩ := exists_nat_gt ((r*(3*(Fintype.card ι:ℝ))-1)/(1-r))
  rw [div_lt_iff₀ (by linarith : 0 < 1-r)] at m
  have p := h.raise u s t
  rw [← add_system,add_zero] at p
  obtain ⟨I,c,e⟩ := represented K p
  have a := z I c
  rw [divisor,e,inv_inv,h.formula] at a
  push_cast at a
  have q := outward_product u s t
  linarith

end
end EPI.Incidence.Coble.GeometricNef
