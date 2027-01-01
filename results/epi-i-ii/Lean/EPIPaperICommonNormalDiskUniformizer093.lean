import EPIPaperICommonNormalParameterTrim093
import EPIActualSurfaceScalars

/-! Paper I, Section 2. The class of the uniformizer is preserved on the first infinitesimal neighbourhood. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open TangentBase Transverse EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open Scheme.IdealSheafData
open PlaneBase BlowBase BlowCenter
open EPI.ExtRow EPI.ExtRow.Thickening
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix EPI.PolynomialJet
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

section
/-! Compatibility with the uniformizer of the whole disk. -/
open Copies (SpecOf)
variable {E F B : Scheme.{u}} (k : F ⟶ B) (u₁ : F ⟶ SpecOf (D K))
  (p : B ⟶ SpecOf (PowerSeries K)) (sq : IsPullback k u₁ p (firstTime K))

theorem first_eps : twoDigits K PowerSeries.X = DualNumber.eps := by
  change jet (PowerSeries.constantCoeff _) (PowerSeries.coeff (0+1) _) = _
  simpa using (show jet (0:K) (1:K) = DualNumber.eps from rfl)

include sq in
theorem parameter_image : k.appTop (baseScalar p PowerSeries.X) = parameterOn K u₁ := by
  exact (Hartogs.scalar_res (twoDigits K) k p u₁ sq.w PowerSeries.X).trans
    (congrArg (Hartogs.scalar F u₁) first_eps)

theorem move_linear (g j : E ⟶ B) [IsClosedImmersion g] [IsClosedImmersion j] (e : g = j) (t : Γ(B,⊤)) (h : g.appTop t = 0)
    (z : j.appTop t = 0) :
    linearTerm g t h ≫
      (eqToIso (congrArg (fun i : E ⟶ B => LineExtension.conormalAlong i.ker i) e)).hom =
      linearTerm j t z := by
  subst j
  simp
end

section
/-! Track the section of the parameter ideal from the whole disk to the first jet. -/
open Copies (SpecOf)
variable {E F B : Scheme.{u}} [E.Over (Spec (.of K))] {L : E.Modules}
  (M : Realized K L) (j : E ⟶ F) [IsClosedImmersion j] (k : F ⟶ B)
  (u₁ : F ⟶ SpecOf (D K)) (p : B ⟶ SpecOf (PowerSeries K))
  (sq : IsPullback k u₁ p (firstTime K))
  (z : E ⟶ SpecOf K) (h : j ≫ u₁ = z ≫ ofRing (Transverse.residue K))
  [IsClosedImmersion k]

theorem full_parameter (w : (M.through j).appTop (parameterOn K u₁) = 0) :
    ∃ a : (M.through (j ≫ k)).appTop (baseScalar p PowerSeries.X) = 0,
      linearTerm (M.through (j ≫ k)) (baseScalar p PowerSeries.X) a ≫
        (fullComparison M j k u₁ p sq z h).hom = linearTerm (M.through j) (parameterOn K u₁) w := by
  have e := parameter_image k u₁ p sq
  have w' : (M.through j ≫ k).appTop (baseScalar p PowerSeries.X) = 0 := by
    rw [Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply,e,w]
  have a : M.through (j ≫ k) = M.through j ≫ k := (Category.assoc _ _ _).symm
  have w₀ : (M.through (j ≫ k)).appTop (baseScalar p PowerSeries.X) = 0 := by rw [a,w']
  have h₀ : M.through j ≫ u₁ = (M.ideal.subschemeι ≫ z) ≫ ofRing (Transverse.residue K) := by
    rw [Realized.through,Category.assoc,h,Category.assoc]
  refine ⟨w₀,?_⟩
  unfold fullComparison
  rw [Iso.trans_hom,← Category.assoc,move_linear _ _ a _ w₀ w']
  exact trim_linear (M.through j) k (disk_square _ _ _ _ sq _ h₀) _ w' _ w e
end

end
end EPI.Incidence.Coble.NormalPencil
