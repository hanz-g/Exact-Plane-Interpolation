import EPIPaperICommonLatticeSurfaceEuler

/-! Tensor compatibility of the actual marked line, including the multiplicities of all ten exceptional ideals. -/
namespace EPI.Incidence.Coble.TwoWeights.Lattice
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Marked hiding X
open BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal Cusp
variable {A B D : Div}

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)
open BlowBase
open EPI.Incidence.Coble.SectionCurve (total Oplus strictClass)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_toInvertibleSheaf_mul)
open TauCeti.AlgebraicGeometry.Chow
attribute [local instance] MvPolynomial.gradedAlgebra

open EPI.Incidence.Coble.ProjCoordinates (graded lin)
open AlgebraicGeometry.Proj.twistingSheaf

theorem plane_power (K : Type u) [Field K] (d : ℕ) :
    mk (Oplus K 2 d) = mk (Oplus K 2 1) ^ (d : ℤ) := by
  apply Proj.lineBundleClass_twistingSheaf_eq_zpow (𝒜:=graded K 2)
    (fun i : ULift.{u} (Fin (2+1)) => MvPolynomial.X i.down) (fun i => lin _ _)
  have r := ProjCoordinates.open_union K 2
  simp only [ProjCoordinates.inclusion_range] at r
  exact top_unique (r.ge.trans (iSup_le (fun i => le_iSup
    (fun j : ULift.{u} (Fin (2+1)) => SectionCurve.patch (R:=K) j.down) (ULift.up i))))

theorem total_add (v : Ten → K × K) (m n : ℕ) :
    mk (total v (m+n)) = mk (total v m) * mk (total v n) := by
  unfold total
  rw [← LineBundleClass.pullback_mk,← LineBundleClass.pullback_mk,
    ← LineBundleClass.pullback_mk,plane_power,plane_power K m,plane_power K n,
    Nat.cast_add,zpow_add,LineBundleClass.pullback_mul]

theorem exceptional_add {X : Scheme.{u}} {I J T : X.IdealSheafData}
    (u : I.IsEffectiveCartier) (w : J.IsEffectiveCartier)
    (t : T.IsEffectiveCartier) (e : T = I * J) :
    mk t.toInvertibleSheaf = mk u.toInvertibleSheaf * mk w.toInvertibleSheaf := by
  subst T
  exact mk_toInvertibleSheaf_mul u w

theorem strict_add (p : Nonnegative A) (q : Nonnegative B) :
    strictClass i (A+B) = strictClass i A * strictClass i B := by
  have ord : ordersOf (A+B) = ordersOf A + ordersOf B := by
    funext j
    exact Int.toNat_add (p.2 j) (q.2 j)
  have t := exceptional_add (ExceptionalWeight.cartier (show Separated (coordsOf v) from separate i) (ordersOf A))
    (ExceptionalWeight.cartier (show Separated (coordsOf v) from separate i) (ordersOf B))
    (ExceptionalWeight.cartier (show Separated (coordsOf v) from separate i) (ordersOf (A+B)))
    ((congrArg (ExceptionalWeight.weight (coordsOf v)) ord).trans (ExceptionalWeight.sum _ _ _))
  unfold strictClass
  rw [Prod.fst_add,Int.toNat_add p.1 q.1,total_add]
  exact (congrArg (_ * ·) t).trans (mul_mul_mul_comm _ _ _ _)

end
end EPI.Incidence.Coble.TwoWeights.Lattice
