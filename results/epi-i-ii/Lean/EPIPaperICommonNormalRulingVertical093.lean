import EPIPaperICommonNormalRulingConormal093
import EPIPaperICommonNormalRulingQuotient093
import EPIPaperICommonNormalRulingMap093
import EPIPaperICommonApplicationTwistOfOnePoint

/-! Paper I, Section 2. The two contributions to the base degree cancel on the exceptional divisor. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {K : Type u} [Field K] {X Y Z : Scheme.{u}}

section
/-! The two projections and the class of the exceptional ideal on every matching square. -/
open TauCeti.AlgebraicGeometry.LineBundleClass
variable (g : Y ⟶ X) (u : Z ⟶ Y)
  (a : Z ⟶ g.ker.blowup) (w : u ≫ g = a ≫ g.ker.blowupToBase)
variable (e : BinaryProj K ≅ Y)
include w

/-- Balance yields a second map to the binary projective line.
The first map is the given projection to the blow-up centre. -/
theorem exceptional_class
    (b : (Scheme.Modules.pullback e.hom).obj ((Scheme.Modules.pullback g).obj g.ker.sheaf) ≅
      L K 2 ⊞ L K 2) :
    ∃ z : Z ⟶ fibreLine K, z ≫ fibreBase K = (u ≫ e.inv) ≫ ProjCoordinates.ground K 1 ∧
      LineBundleClass.pullback a (mk (excMinus g.ker)) =
        LineBundleClass.pullback (u ≫ e.inv) (mk (binaryLine K 2)) *
        LineBundleClass.pullback z (mk (fibreTwist K 1)) := by
  obtain ⟨q,hq⟩ := exceptional_pair g u a w e (L K 2) b
  let A := (InvertibleSheaf.pullback (u ≫ e.inv)).obj (binaryLine K 2)
  let B := (InvertibleSheaf.pullback a).obj (excMinus g.ker)
  rw [LineBundleClass.pullback_mk,LineBundleClass.pullback_mk]
  let t : A.obj ⊞ A.obj ⟶ B.obj := q
  have : Epi t := hq
  exact quotient_class _ A B t
end

section
/-! The base degree of the corrected restriction vanishes for all integral exponents. -/
open TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.Applications (old_twist_zpow)

theorem cancel_degrees (p : Z ⟶ BinaryProj K) (z : Z ⟶ fibreLine K) (n : ℤ) :
    LineBundleClass.pullback p (mk (binaryLine K (-2 * n))) *
      (LineBundleClass.pullback p (mk (binaryLine K 2)) *
       LineBundleClass.pullback z (mk (fibreTwist K 1))) ^ n =
      LineBundleClass.pullback z (mk (fibreTwist K n)) := by
  have e (i : ℤ) : mk (binaryLine K i) = mk (binaryLine K 1) ^ i := old_twist_zpow K i
  rw [e (-2 * n),e 2,fibre_twist (K:=K) n,LineBundleClass.pullback_zpow,
    LineBundleClass.pullback_zpow,LineBundleClass.pullback_zpow,mul_zpow,
    ← zpow_mul,← mul_assoc,← zpow_add,neg_mul,neg_add_cancel,zpow_zero,one_mul]
end

section
/-! Restriction of the signed correction as the pullback from the constructed second map. -/
open TauCeti.AlgebraicGeometry.LineBundleClass
variable (g : Y ⟶ X) (u : Z ⟶ Y)
  (a : Z ⟶ g.ker.blowup) (w : u ≫ g = a ≫ g.ker.blowupToBase)
variable (e : BinaryProj K ≅ Y)
include w
variable (z : Z ⟶ fibreLine K)
  (eq : LineBundleClass.pullback a (mk (excMinus g.ker)) =
        LineBundleClass.pullback (u ≫ e.inv) (mk (binaryLine K 2)) *
        LineBundleClass.pullback z (mk (fibreTwist K 1)))
include eq

theorem corrected_vertical_class (M : InvertibleSheaf X) (n : ℤ)
    (h : LineBundleClass.pullback (e.hom ≫ g) (mk M) = mk (binaryLine K (-2 * n))) :
    LineBundleClass.pullback a (mk (corrected g.ker M n)) =
      LineBundleClass.pullback z (mk (fibreTwist K n)) := by
  have b : a ≫ g.ker.blowupToBase = (u ≫ e.inv) ≫ (e.hom ≫ g) := by
    rw [Category.assoc,e.inv_hom_id_assoc,w]
  rw [corrected_pull,b,← LineBundleClass.pullback_comp,h,eq,cancel_degrees]

theorem corrected_vertical (M : InvertibleSheaf X) (n : ℤ)
    (h : LineBundleClass.pullback (e.hom ≫ g) (mk M) = mk (binaryLine K (-2 * n))) :
    Nonempty ((Scheme.Modules.pullback a).obj (corrected g.ker M n).obj ≅
      (Scheme.Modules.pullback z).obj (fibreTwist K n).obj) := by
  have t := corrected_vertical_class g u a w e z eq M n h
  rw [LineBundleClass.pullback_mk,LineBundleClass.pullback_mk,mk_eq_mk_iff] at t
  exact t
end

end
end EPI.Incidence.Coble.NormalPencil
