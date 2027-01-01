import EPIPaperIScalarSingleLineCut

/-! Order greater than the degree forces a global section to vanish. Only the value of the framed section on one affine open is used. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

variable {U : X.Opens} {T : X.Modules} {r : ℕ}

open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]


theorem frame_order [QuasiSeparatedSpace X] (d : I.IsEffectiveCartier)
    (p : (I.support : Set X) ⊆ U) (a : IsAffineOpen U)
    (b : LineFrame L.obj U) (x : Γ(L.obj,⊤)) (z : b.read x ∈ I.ideal ⟨U,a⟩ ^ r)
    (l : L.eulerDegree K + r * d.toInvertibleSheaf.eulerDegree K < 0) :
    x = 0 := by
  obtain ⟨y,e,_⟩ := lift_ideal (I^r) (vector L) x (restrict_power_zero I p a b x z)
  let T : InvertibleSheaf X := L ⊗ (TauCeti.isEffectiveCartier_pow d r).toInvertibleSheaf
  have h : T.eulerDegree K < 0 := by
    rw [← LineBundleClass.eulerDegree_mk]
    unfold T
    rw [LineBundleClass.mk_tensorObj,LineBundleClass.mk_toInvertibleSheaf_pow,
      LineBundleClass.eulerDegree_mul_of_smooth,class_pow]
    exact l
  have w := negative_zero T h
  have f : y = 0 := @Subsingleton.elim Γ(T.obj,⊤) w y 0
  rw [← e,f,map_zero]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
