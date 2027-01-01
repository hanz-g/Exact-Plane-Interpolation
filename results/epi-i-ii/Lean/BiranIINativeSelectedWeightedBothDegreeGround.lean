import BiranIINativeSelectedWeightedDegreeHZero

/-! Exact fixed-scheme scalar tail for the original selected marked
vertical component. The native sections and both marked tuple maps
use the given actual rS, rB and blowdown. This avoids elaborating two
dependent ground instances inside the large original physical telescope. -/
namespace BiranII.NativeSelectedWeightedBothDegreeGround
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection
open BiranII.NativeSelectedWeightedDegreeHZero BiranII.NativeWeightedLineKernel
open BiranII.NativeIsoGroundGlobalSections
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v

def BothDegreeGroundComparison
    (k : Type u) [Field k] {X E : Scheme.{u}}
    (rS : E ⟶ Spec (CommRingCat.of k)) (rB : X ⟶ Spec (CommRingCat.of k))
    (p : X ⟶ E) (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (H : X.IdealSheafData) (L : X.Modules)
    {ι : Type v} (s : Finset ι) (J : ι → E.IdealSheafData) (n : ι → ℕ)
    (d : ℕ) : Prop :=
    let Q := (Scheme.Modules.pullback w).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (d : ℤ))
    let Qminus := (Scheme.Modules.pullback w).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) ((d : ℤ)-1))
    let Lminus := siteTensor ((Scheme.Modules.pullback p).obj Qminus) H.sheaf
    let _ : E.Over (Spec (CommRingCat.of k)) := ⟨rS⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    Nonempty (L ≅ siteTensor ((Scheme.Modules.pullback p).obj Q) H.sheaf) ∧
    Nonempty (Γ(Lminus,⊤) ≃ₗ[k] LinearMap.ker (nativeGroundWeightedTupleEval k s J n Qminus)) ∧
    Nonempty (Γ(L,⊤) ≃ₗ[k] LinearMap.ker (nativeGroundWeightedTupleEval k s J n Q))

theorem actual_native_selected_weighted_both_degree_ground
    (k : Type u) [Field k] {X E : Scheme.{u}}
    (rS : E ⟶ Spec (CommRingCat.of k)) (rB : X ⟶ Spec (CommRingCat.of k))
    (p : X ⟶ E) (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (H : X.IdealSheafData) (L : X.Modules)
    {ι : Type v} (s : Finset ι) (J : ι → E.IdealSheafData) (n : ι → ℕ)
    (d : ℕ)
    (hOver : p ≫ rS = rB) (K : E.IdealSheafData)
    (eH : (Scheme.Modules.pushforward p).obj H.sheaf ≅ K.sheaf)
    (hK : K = ∏ a ∈ s, J a ^ n a)
    (hd : Pairwise (fun a b => Disjoint ((J a).support : Set ↥E) ((J b).support : Set ↥E)))
    (eF : Nonempty (L ≅ siteTensor ((Scheme.Modules.pullback p).obj
      ((Scheme.Modules.pullback w).obj (Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (d : ℤ)))) H.sheaf)) :
    BothDegreeGroundComparison k rS rB p w H L s J n d := by
  unfold BothDegreeGroundComparison
  intro Q Qminus Lminus overE overB
  let _ : E.Over (Spec (CommRingCat.of k)) := overE
  let _ : X.Over (Spec (CommRingCat.of k)) := overB
  let _ : p.IsOver (Spec (CommRingCat.of k)) := ⟨hOver⟩
  have hMinus := actual_native_selected_weighted_degree_hZero k p w H K eH s J n hK hd ((d : ℤ)-1)
  obtain ⟨ePos⟩ := actual_native_selected_weighted_degree_hZero k p w H K eH s J n hK hd (d : ℤ)
  obtain ⟨eL⟩ := eF
  exact ⟨⟨eL⟩,hMinus,⟨(nativeActualModuleIsoGroundSections k eL).trans ePos⟩⟩

end
end BiranII.NativeSelectedWeightedBothDegreeGround
