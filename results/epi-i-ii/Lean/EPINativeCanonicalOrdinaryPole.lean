import EPINativeCommonOrdinaryDoublePoint
import TauCeti.AlgebraicGeometry.Curves.Differentials
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-! The actual non-Weierstrass pole point on the same smooth genus-two
curve. At a rational point distinct from the prescribed P, the full
native canonical section space injects into the literal spatial double
point. No ordinary-point condition is assumed on a chosen pole. -/
namespace EPI.NativeCanonicalOrdinaryPole
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open scoped AlgebraicGeometry
universe u

theorem actual_native_genus_two_canonical_ordinary_pole
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (p : Spec (.of k) ⟶ X)
    (hp : p ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hg : Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2) :
    ∃ q₀ : Spec (.of k) ⟶ X, q₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _ ∧
      q₀ (IsLocalRing.closedPoint k) ≠ p (IsLocalRing.closedPoint k) ∧
      let j := (q₀.ker^2).subschemeι
      Function.Injective (j.pullbackSectionsLE
        (InvertibleSheaf.relativeDifferentials k X).obj ⊤ ⊤ j.preimage_top.ge) := by
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 1
  let Ω := InvertibleSheaf.relativeDifferentials k X
  have hΩ : Module.finrank k (Cohomology Ω.obj 0) = 2 := by
    change Module.finrank k (Cohomology (InvertibleSheaf.relativeDifferentials k X).obj 0) = 2
    rw [InvertibleSheaf.relativeDifferentials_obj]
    have h := finrank_cohomology_zero_relativeDifferentials_of_smooth (k := k) (X := X)
    rw [Scheme.genus_def] at h
    exact h.trans hg
  have hDim : Module.finrank k Γ(Ω.obj,⊤) = 2 :=
    (cohomologyZeroBaseLinearEquiv k X Ω.obj).finrank_eq.symm.trans hΩ
  let : Module.Finite k Γ(Ω.obj,⊤) := Module.finite_of_finrank_pos (by rw [hDim]; decide)
  let b := Module.finBasisOfFinrankEq k Γ(Ω.obj,⊤) hDim
  have indep {V : Type u} [AddCommGroup V] [Module k V] (B : Module.Basis (Fin 2) k V) :
      ∀ c : k, B 1 ≠ c • B 0 := by
    intro c h
    have h₁ : B.coord 1 (B 1) = 1 := by simp [Module.Basis.coord_apply,Module.Basis.repr_self]
    have h₀ : B.coord 1 (B 0) = 0 := by simp [Module.Basis.coord_apply,Module.Basis.repr_self]
    have e := congrArg (B.coord 1) h
    have hR : B.coord 1 (c • B 0) = 0 :=
      ((B.coord 1).map_smul c (B 0)).trans
        ((congrArg (fun z : k => c • z) h₀).trans (smul_zero c))
    exact one_ne_zero (h₁.symm.trans (e.trans hR))
  obtain ⟨q,hq,hnp,_,hP,_⟩ :=
    EPI.NativeCommonOrdinaryDoublePoint.actual_native_common_ordinary_double_point
      k p p hp hp Ω Ω (b 0) (b 1) (b 0) (b 1)
      (b.ne_zero 0) (indep b) (b.ne_zero 0) (indep b)
  let j := (q.ker^2).subschemeι
  have basisInj (A : X.Modules) (B : Module.Basis (Fin 2) k Γ(A,⊤))
      (hP : ∀ a b : k, j.pullbackSectionsLE A ⊤ ⊤ j.preimage_top.ge
        (a • B 0 + b • B 1) = 0 → a = 0 ∧ b = 0) :
      Function.Injective (j.pullbackSectionsLE A ⊤ ⊤ j.preimage_top.ge) := by
    let e := j.pullbackSectionsLE A ⊤ ⊤ j.preimage_top.ge
    have hzero (z : Γ(A,⊤)) (hz : e z = 0) : z = 0 := by
      have hRep : z = B.repr z 0 • B 0 + B.repr z 1 • B 1 := by
        simpa only [Fin.sum_univ_two] using (B.sum_repr z).symm
      have hRepEval : e (B.repr z 0 • B 0 + B.repr z 1 • B 1) = 0 :=
        (congrArg e hRep).symm.trans hz
      have hh := hP (B.repr z 0) (B.repr z 1) hRepEval
      rw [hRep,hh.1,hh.2,zero_smul,zero_smul,add_zero]
    intro x y h
    apply sub_eq_zero.mp
    apply hzero
    exact (map_sub e x y).trans (sub_eq_zero.mpr h)
  exact ⟨q,hq,hnp,basisInj Ω.obj b hP⟩

end
end EPI.NativeCanonicalOrdinaryPole
