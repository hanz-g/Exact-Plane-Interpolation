import EPIPaperICommonApplicationSmallPolesOnSurvivors
import EPIPaperIActualOriginalOrdinaryFormalCurvePoint
import EPIPaperICurveOrdinaryOpen

/-! A linear lift to actual residual sections respecting the already imposed slow image -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}
variable (A : MarkedRows v f s)

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image


attribute [local instance] openAlgebra
variable {T : Div} {q p a c : ℕ}

open scoped Polynomial
open EPI.MovingZero.Binary (liftsKernel initialJets kernel_readout)
variable (U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)))

open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble (restrictTo)
open MvPolynomial hiding X C constantCoeff
open EPI.Incidence.Coble.BlowBase (coordsOf)
open EPI.Incidence.Coble.ProjCoordinates
variable (N : A.G.rows)
variable {O : Fin 2 → K}


theorem MarkedRows.lift_surviving (k : U ≤ A.survivingOnFast N D P z) :
    ∃ l : U →ₗ[K] Γ(strict v (EPI.Mixed.residual D P),⊤),
      ∀ u : U, along A.C (strict v (EPI.Mixed.residual D P)) (l u) = u.val ∧
        l u ∈ A.S.pass N D (EPI.Mixed.residual D P) z.num.toNat z.den P.b.toNat P.a.toNat := by
  let B := A.S.pass N D (EPI.Mixed.residual D P) z.num.toNat z.den P.b.toNat P.a.toNat
  let φ := (along A.C (strict v (EPI.Mixed.residual D P))).domRestrict B
  obtain ⟨v,t⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_rangeRestrict φ))
  let j : U →ₗ[K] LinearMap.range φ := Submodule.inclusion k
  refine ⟨B.subtype.comp (v.comp j),fun u => ⟨?_,(v (j u)).property⟩⟩
  exact congrArg Subtype.val (LinearMap.congr_fun t (j u))

abbrev MarkedRows.planeOn (T : Div) :=
  (Coble.restrictTo v f T).comp (planeEquiv A.i T).toLinearMap

theorem MarkedRows.plane_iff (D T : Div) (n : ¬ f ∣ s)
    (u w : Γ(strict v T,⊤)) :
    A.planeOn T u = A.planeOn T w ↔ along A.C (strict v T) u = along A.C (strict v T) w := by
  let _ := A.integralF
  conv_lhs => rw [← sub_eq_zero,← map_sub]
  conv_rhs => rw [← sub_eq_zero,← map_sub]
  exact ((A.F.charts 0 D T).vanish_iff n (u-w)).symm

end
end EPI.Incidence.Coble.TwoWeights.Applications
