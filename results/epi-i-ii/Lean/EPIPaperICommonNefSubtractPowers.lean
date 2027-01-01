import EPIPaperICommonNefMultiply

/-! An empty line stays empty after any multiple of an arbitrary effective Cartier divisor is removed. -/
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

variable [X.IsProjectiveOver K] {A B : LineBundleClass X}
  {I : X.IdealSheafData} (d : topologicalKrullDim X ≤ 2)


include d in
theorem remove (c : I.IsEffectiveCartier) (h : betti K B 0 = 0) (k : ℕ) :
    betti K (B * mk c.toInvertibleSheaf^k) 0 = 0 := by
  induction k with
  | zero => rwa [pow_zero,mul_one]
  | succ k ih =>
    rw [pow_succ,← mul_assoc]
    exact Nat.eq_zero_of_le_zero ((subtract K d c _).1.trans_eq ih)

omit [X.IsProjectiveOver K] in
theorem represented [IsIntegral X] (h : 0 < betti K A 0) :
    ∃ (I : X.IdealSheafData) (c : I.IsEffectiveCartier), mk c.toInvertibleSheaf = A⁻¹ := by
  obtain ⟨L,rfl⟩ := mk_surjective A
  rw [betti_zero] at h
  have := Module.nontrivial_of_finrank_pos h
  obtain ⟨x,q⟩ := exists_ne (0 : Γ(L.obj,⊤))
  exact L.exists_isEffectiveCartier_of_ne_zero x q

include d in
theorem top_bound [IsIntegral X] (h : 0 < betti K A 0) (B : LineBundleClass X) :
    betti K (B*A) 2 ≤ betti K B 2 := by
  obtain ⟨I,u,e⟩ := represented K h
  have p := (subtract K d u (B * A)).2
  rwa [e,mul_inv_cancel_right] at p

end
end EPI.Incidence.Coble.GeometricNef
