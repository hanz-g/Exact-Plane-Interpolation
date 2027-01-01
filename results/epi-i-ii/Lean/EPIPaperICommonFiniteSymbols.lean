import EPIActualDiskCodimension
import EPIPaperICommonFiniteComparison

/-! It suffices to control the two predecessor ranks and the two top images in a single residual space. -/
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


variable (i : Function.Injective v)


theorem compare_symbols (h : centres b = v) (d : 0 ≤ D.1)
    (X : Actual v A (fibre K x)) (Y : Actual v B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y)) (hq : 0 < q) (hp : 0 < p)
    (ha : 0 < a) (hc : 0 < c) (t : D - (a • A + c • B) = T)
    (wf : q*a ≤ w) (ws : p*c ≤ w)
    {P : Submodule K Γ(strict v T,⊤)} {d₁ d₂ : ℕ}
    (df : deficit D b x y q p a c ≤ d₁ + d₂)
    (top : constrained i T (fibre K x) (fibre K y) (topImages D b x y p a c hq)
      (topImages D b y x q c a hp) ≤ P) :
    FiniteComparison e i D T (fibre K x) (fibre K y) a c w P d₁ d₂ := by
  apply compare_from_codim e i X.nz Y.nz ((Nat.mul_pos hq ha).trans_le wf)
  let U := tested D T v b x y a c hq hp
  have u : finrank K (imageAt e D w) ≤
      finrank K (imageAt e D w ⊓ U.comap (plane e D) : Submodule K _) + deficit D b x y q p a c := by
    rw [image_rank,intersection_rank]
    exact exceptions d h X Y cop hq hp ha hc t wf ws
  have : Module.Finite K Γ(strict (centres b) D,⊤) := Module.Finite.equiv (planeEquiv e D).symm
  refine u.trans (Nat.add_le_add (Submodule.finrank_mono (inf_le_inf_left _ ?_)) df)
  intro z hz
  exact put_back_le i top a c hz

end
end EPI.Incidence.Coble.TwoWeights.Disk
