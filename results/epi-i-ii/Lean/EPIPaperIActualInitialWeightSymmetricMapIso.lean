import EPIPaperIActualInitialWeightSymmetricChartBijective
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Quasicoherent

/-! The actual native canonical map is an isomorphism on the same
global regular weighted chart cover. The source and target are the
native pulled symmetric and Rees powers themselves. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits Opposite RingTheory.Sequence
open EPIPaperI.ActualInitialWeightRees
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {X G : Scheme.{u}}

/-- The canonical native map is an isomorphism on the specified curve,
from the exact actual regular pair equations on its ambient affine
cover. There is no assumed local basis or dimension. -/
theorem actual_native_weighted_sym_pow_map_isIso {ι : Type v}
    (j : G ⟶ X) [IsClosedImmersion j] (K : X.IdealSheafData) (t : Γ(X,⊤))
    (ν m : ℕ) (hν : 0 < ν) (U : ι → X.affineOpens)
    (hcover : ⨆ i, (U i).val = ⊤) (x : ∀ i, Γ(X,(U i).val))
    (hK : ∀ i, K.ideal (U i) =
      Ideal.span ({x i,(X.presheaf.map (U i).val.leTop.op t)^ν} : Set Γ(X,(U i).val)))
    (hJ : ∀ i, j.ker.ideal (U i) =
      Ideal.span ({x i,X.presheaf.map (U i).val.leTop.op t} : Set Γ(X,(U i).val)))
    (hreg : ∀ i, IsWeaklyRegular Γ(X,(U i).val)
      [x i,X.presheaf.map (U i).val.leTop.op t]) :
    IsIso (actual_native_pulled_rees_sym_pow_map j K m) := by
  let M : G.Modules := nativePulledReesSymPower j K m
  let N : G.Modules := (Scheme.Modules.pullback j).obj (K^m).sheaf
  let φ : M ⟶ N := actual_native_pulled_rees_sym_pow_map j K m
  let : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_symmetricPower m
    ((Scheme.Modules.pullback j).obj K.sheaf)
  let : N.IsQuasicoherent := by
    change ((Scheme.Modules.pullback j).obj (K^m).sheaf).IsQuasicoherent
    infer_instance
  let V : ι → G.Opens := fun i => j ⁻¹ᵁ (U i).val
  have hV (i : ι) : IsAffineOpen (V i) := (U i).property.preimage j
  have hVcover : ⨆ i, V i = ⊤ := by
    change (⨆ i, j ⁻¹ᵁ (U i).val) = ⊤
    rw [← Scheme.Hom.preimage_iSup,hcover,Scheme.Hom.preimage_top]
  exact Scheme.Modules.Hom.isIso_of_bijective_app φ hV hVcover fun i =>
    actual_native_weighted_sym_pow_map_bijective_chart j K (U i) (x i)
      (X.presheaf.map (U i).val.leTop.op t) ν m hν (hreg i) (hK i) (hJ i)

end
end EPIPaperI.ActualInitialWeightIdeals
