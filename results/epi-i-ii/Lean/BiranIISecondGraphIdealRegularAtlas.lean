import BiranIINativeExceptionalRegularPrincipalAtlas
import BiranIISecondNativeExceptionalIdealOnCut
import BiranIIOriginalTauRatioGraphPowers

namespace BiranII.SecondGraphIdealRegularAtlas
open AlgebraicGeometry CategoryTheory reesAlgebra
open EPI.ActualNativeRegularIdealPullback
open BiranII.NativeExceptionalRegularPrincipalAtlas
open BiranII.OriginalTauRatioGraphPowers BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.SecondNativeExceptionalIdealOnCut
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem original_graph_exceptional_power_regular
    {C B : Type u} [CommRing C] [CommRing B] (J : Ideal B)
    (axis : Fin 2 → C) (φ : MvPolynomial (Fin 2) C →+* B)
    (hGraph : J = (RingHom.ker (MvPolynomial.eval axis)).map φ) (n : ℕ) :
    RegularPrincipalAroundEveryPoint (firstNativeExceptionalIdealSheaf J ^ n) := by
  let x : Fin 2 → B := fun b => φ (MvPolynomial.X b - MvPolynomial.C (axis b))
  have hxJ : Ideal.span (Set.range x) = J := by
    rw [hGraph, ratio_graph_eval_kernel, Ideal.map_span, ← Set.range_comp']
  let hx (b : Fin 2) : x b ∈ J := hxJ ▸ Ideal.subset_span ⟨b,rfl⟩
  exact native_exceptional_power_regular_principal_atlas J x hx hxJ n

theorem original_horizontal_ideal_regular_on_same_cut_open
    {C B B₀ : Type u} [CommRing C] [CommRing B] [CommRing B₀]
    (f : B →+* B₀) (J : Ideal B)
    (Gr : grade J →+*ᵍ grade (J.map f))
    (hi : HomogeneousIdeal.irrelevant (grade (J.map f)) ≤
      (HomogeneousIdeal.irrelevant (grade J)).map Gr)
    (h : Proj.map Gr hi ≫ Proj.toSpecCoeff (R := B) (grade J) =
      Proj.toSpecCoeff (R := B₀) (grade (J.map f)) ≫ Spec.map (CommRingCat.ofHom f))
    {X T : Scheme.{u}} (D : X.IdealSheafData) (n : ℕ)
    (j : Proj (grade J) ⟶ X) (l : T ⟶ X) (ℓ : Proj (grade (J.map f)) ⟶ T)
    (hl : ℓ ≫ l = Proj.map Gr hi ≫ j)
    (hD : D.comap j = firstNativeExceptionalIdealSheaf J ^ n)
    (axis : Fin 2 → C) (φ : MvPolynomial (Fin 2) C →+* B)
    (hGraph : J = (RingHom.ker (MvPolynomial.eval axis)).map φ) :
    RegularPrincipalAroundEveryPoint ((D.comap l).comap ℓ) := by
  have hcut : J.map f = (RingHom.ker (MvPolynomial.eval axis)).map (f.comp φ) :=
    (congrArg (Ideal.map f) hGraph).trans (Ideal.map_map φ f)
  have hEq := actual_horizontal_ideal_on_lifted_cut_open f J Gr hi h D n j l ℓ hl hD
  rw [hEq]
  exact original_graph_exceptional_power_regular (J.map f) axis (f.comp φ) hcut n

end
end BiranII.SecondGraphIdealRegularAtlas
