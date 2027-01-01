import EPIEllipticReflectOrder

/-! In a chart with a base parameter, the entire filtration can be tested by Taylor coefficients at the marked point. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {π : V ⟶ M.obj} {z : j ≫ π = 0}

variable {K S : Type u} [Field K] [Field S] [Algebra K S] [X.Over (Spec (.of K))]
  [V.IsQuasicoherent] {I : X.IdealSheafData} {u₀ : ℕ → ℕ}
  (t : Branch.AtTrace (K:=K) I K) (B : Chart j π L.obj)
  (h : t.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ B.domain)
attribute [local instance] openAlgebra

open EPI.Elliptic


structure Parameter : Prop where
  supported : (I.support : Set X) ⊆ B.domain
  simple : SimpleIdeal K (I.ideal ⟨B.domain,B.affine⟩)
  parameter : ∃ u : Γ(X,B.domain), t.taylor h u = PowerSeries.X

theorem flag_test [QuasiSeparatedSpace X] (a₀ : (ShortComplex.mk j π z).ShortExact)
    (p : Parameter t B h) (d : Monotone u₀)
    (x : Γ(symPow V m ⊗ L.obj,⊤)) :
    x ∈ sections K j π I u₀ m L.obj ↔
      ∀ i : Fin (m+1), PowerSeries.X^(u₀ i) ∣ germRows t B h m x i := by
  refine ⟨fun e i => germRows_order t B h ⟨x,e⟩ i,fun w => ?_⟩
  apply (one_chart a₀ B.affine B.good B.twist I p.supported d x).mpr
  obtain ⟨u,k⟩ := p.parameter
  intro i
  exact p.simple.reflect (fun _ e => t.trace h B.affine e) k (w i)

theorem rectangle_zero [QuasiSeparatedSpace X] (a₀ : (ShortComplex.mk j π z).ShortExact)
    (p : Parameter t B h) {r : ℕ} (d : sections K j π I (fun _ => r) m L.obj = ⊥)
    (x : Γ(symPow V m ⊗ L.obj,⊤))
    (e : ∀ i k, k < r → PowerSeries.coeff k (germRows t B h m x i) = 0) :
    x = 0 := by
  apply (Submodule.eq_bot_iff _).mp d
  exact (flag_test t B h a₀ p monotone_const x).mpr fun i =>
    PowerSeries.X_pow_dvd_iff.mpr (e i)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
