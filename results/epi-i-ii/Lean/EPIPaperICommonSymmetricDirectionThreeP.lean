import EPIPaperICommonSymmetricDirectionIntrinsic
import EPIMixedSpeedWindow

/-! I §6. The speed inequality fixes the length-three flag simultaneously in all symmetric degrees -/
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
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {D M L : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]

variable {D' M' : InvertibleSheaf X} {j' : D'.obj ⟶ V} {q' : V ⟶ M'.obj}
  {z' : j' ≫ q' = 0} {e : LineFrame D.obj U} {e' : LineFrame D'.obj U}
  {b c : Pair V U} {d : ℕ}

open Branch
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] [IsSeparated (X ↘ Spec (.of K))]
  {I : X.IdealSheafData}


open EPI.Mixed
theorem contact_three {z : ℚ} {P : Powers} (t : Contact P z) :
    z.den < 3 * z.num.toNat := by
  have m := t.lower
  rw [← t.numerator.2,div_lt_div_iff₀ (by norm_num : (0:ℝ)<3)
    (by exact_mod_cast z.den_pos)] at m
  rw [one_mul,mul_comm] at m
  exact_mod_cast m

theorem three_P (P : RationalSection K I) (L : InvertibleSheaf X)
    (a : (ShortComplex.mk j q z).ShortExact) (a' : (ShortComplex.mk j' q' z').ShortExact)
    (p : (pullback (I^3).subschemeι).map (j ≫ q') = 0)
    {r : ℚ} {B : Powers} (t : Contact B r) (m : ℕ) :
    actualSaturatedWeightedSections (K:=K) j q I
        (order r.den r.num.toNat B.a.toNat B.b.toNat) m L.obj =
      actualSaturatedWeightedSections (K:=K) j' q' I
        (order r.den r.num.toNat B.a.toNat B.b.toNat) m L.obj :=
  order_by_direction P L a a' p (contact_three t).le _ _ _

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
