import EPIPaperIScalarComponentPowers
import EPIEllipticMarkedCubicFrameTransport

/-! Reduce both endpoint equalities to equality of line classes. No distinguished coordinates on the two components are required. -/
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

open EPI.Incidence.Coble.Copies (SpecOf)
open Branch Lift
variable {K : Type u} [Field K]
    {X Y Z : Scheme.{u}} {M N F G : X.Modules} {U V : X.Opens}
    {q : Y ⟶ X} {p : SpecOf K ⟶ Y}
    {i : (pullback q).obj M ≅ (pullback q).obj N}
    {f : LineFrame M U} {g : LineFrame N U} {r : K}
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {D : TwoEnds K X Y Z} {a b a' b' : Bool → K}
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_tensorProduct)
variable {H J : LineBundleClass X}

open EPI.Elliptic.MarkedCubic

theorem TwoEnds.Transport.balance (t : D.Transport H a b) (v : D.Transport H⁻¹ a' b') :
    CompatibleEnds a b a' b' := by
  have w := t.mul v
  rw [mul_inv_cancel] at w
  obtain ⟨c,h⟩ := w.trivial
  exact ⟨c,fun i => by simpa only [Pi.mul_apply,mul_assoc] using h i⟩

theorem TwoEnds.Transport.marks (t : D.Transport H⁻¹ (b / a) 1) (v : D.Transport H b' a') :
    CompatibleEnds a b a' b' := by
  have w := v.balance t
  obtain ⟨c,h⟩ := w
  refine ⟨c⁻¹,fun i => ?_⟩
  have nz := (t.nonzero i).1
  rw [Pi.div_apply] at nz
  have na : a i ≠ 0 := by intro e; simp [e] at nz
  specialize h i
  rw [Pi.div_apply,Pi.one_apply,mul_one,← mul_div_assoc,div_eq_iff na] at h
  symm
  rw [Units.val_inv_eq_inv_val,mul_assoc,inv_mul_eq_iff_eq_mul₀ c.ne_zero]
  simpa only [mul_comm,mul_assoc,mul_left_comm] using h

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
