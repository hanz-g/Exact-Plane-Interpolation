import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The actual scheme kernel of a pair of closed sections on their
Cartesian product over the common base. The result gives the
scheme-theoretic zero-parameter marked centre, not only its support. -/
namespace EPI.ActualCartesianClosedSectionPairKernel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData
set_option autoImplicit false
noncomputable section
universe u

/-- Given a Cartesian product over the actual common base M, the
kernel of the simultaneous lift of two closed sections equals the
sum of their actual pulled ideal sheaves. -/
theorem actual_cartesian_closed_section_pair_kernel
    {M U V X : Scheme.{u}}
    (p : U ⟶ M) (q : V ⟶ M)
    (f : X ⟶ U) (g : X ⟶ V) (hPB : IsPullback f g p q)
    (a : M ⟶ U) (b : M ⟶ V)
    [IsClosedImmersion a] [IsClosedImmersion b]
    (ha : a ≫ p = 𝟙 M) (hb : b ≫ q = 𝟙 M)
    (m : M ⟶ X) (hmf : m ≫ f = a) (hmg : m ≫ g = b) :
    m.ker = a.ker.comap f ⊔ b.ker.comap g := by
  let I : X.IdealSheafData := a.ker.comap f ⊔ b.ker.comap g
  change m.ker = I
  apply le_antisymm
  · let j : I.subscheme ⟶ X := I.subschemeι
    have hA : a.ker ≤ (j ≫ f).ker := by
      change a.ker ≤ I.map f
      exact (le_map_iff_comap_le).mpr le_sup_left
    have hB : b.ker ≤ (j ≫ g).ker := by
      change b.ker ≤ I.map g
      exact (le_map_iff_comap_le).mpr le_sup_right
    let l : I.subscheme ⟶ M := IsClosedImmersion.lift a (j ≫ f) hA
    let r : I.subscheme ⟶ M := IsClosedImmersion.lift b (j ≫ g) hB
    have hL : l ≫ a = j ≫ f := IsClosedImmersion.lift_fac a (j ≫ f) hA
    have hR : r ≫ b = j ≫ g := IsClosedImmersion.lift_fac b (j ≫ g) hB
    have hl : l = j ≫ f ≫ p := by
      calc
        l = l ≫ a ≫ p := by rw [ha, Category.comp_id]
        _ = j ≫ f ≫ p := by rw [← Category.assoc, hL, Category.assoc]
    have hr : r = j ≫ g ≫ q := by
      calc
        r = r ≫ b ≫ q := by rw [hb, Category.comp_id]
        _ = j ≫ g ≫ q := by rw [← Category.assoc, hR, Category.assoc]
    have hlr : l = r := hl.trans
      ((congrArg (fun d : X ⟶ M => j ≫ d) hPB.w).trans hr.symm)
    have hj : l ≫ m = j := by
      apply hPB.hom_ext
      · rw [Category.assoc, hmf, hL]
      · rw [Category.assoc, hmg, hlr, hR]
    calc
      m.ker ≤ (l ≫ m).ker := l.le_ker_comp m
      _ = j.ker := congrArg Scheme.Hom.ker hj
      _ = I := I.ker_subschemeι
  · change a.ker.comap f ⊔ b.ker.comap g ≤ m.ker
    apply sup_le
    · apply (le_map_iff_comap_le).mp
      rw [map_ker, hmf]
    · apply (le_map_iff_comap_le).mp
      rw [map_ker, hmg]

end
end EPI.ActualCartesianClosedSectionPairKernel
