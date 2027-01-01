import EPINativeProjectedClosedJetRank
import EPINativeProjectedFixedObstruction

/-! The exact native dimension-four consequence, for the already verified
projected short-exact row and the actual surjective observation. The original
motion is specialized in a separate declaration to avoid expanding the
dependent marked geometry during the native rank calculation. -/
namespace EPI.NativeProjectedClosedJet
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyδBaseLinear)
open scoped AlgebraicGeometry
universe u

def FourData
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (V W : X.Modules) (D : X.IdealSheafData) (b : V ⟶ W) : Prop :=
    ∃ B₀ : Submodule k Γ(V,⊤),
      Module.Finite k Γ(V,⊤) ∧ Module.Finite k B₀ ∧
      (∀ x : Γ(V,⊤), x ∈ B₀ ↔
        ((Scheme.Modules.pullback D.subschemeι).map b).app ⊤
          (D.subschemeι.pullbackSectionsLE V ⊤ ⊤ D.subschemeι.preimage_top.ge x) = 0) ∧
      Module.finrank k B₀ = 4

theorem actual_native_projected_closed_jet_four
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (A V : X.Modules) (M : InvertibleSheaf X) (D : X.IdealSheafData)
    (a : A ⟶ V) (b : V ⟶ M.obj) (w : a ≫ b = 0)
    (hS : (ShortComplex.mk a b w).ShortExact)
    (hObs : Function.Surjective (EPI.NativeProjectedFixedObstruction.map k D
      (show EPI.ExtRow A M.obj from ⟨V,a,b,w,hS⟩)))
    (hUnit₀ : Module.finrank k Γ(A,⊤) = 1)
    (hUnit₁ : Module.finrank k (Cohomology A 1) = 2)
    (hM₀ : Module.finrank k Γ(M.obj,⊤) = 8)
    (hTw₀ : Module.finrank k Γ(M.obj ⊗ D.sheaf,⊤) = 5) :
    FourData k V M.obj D b := by
  have hData := actual_native_projected_closed_jet k A V M D a b w hS
  have hRank := actual_native_projected_closed_jet_rank k A V M D a b w hS
    hData hUnit₀ hUnit₁ hM₀ hTw₀
  let i : M.obj ⊗ D.sheaf ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
  let obs : Γ(M.obj ⊗ D.sheaf,⊤) →ₗ[k] Cohomology A 1 :=
    (cohomologyδBaseLinear k X hS 0 1 rfl).comp
      ((cohomologyMapBaseLinear k X i 0).comp
       (cohomologyZeroBaseLinearEquiv k X (M.obj ⊗ D.sheaf)).symm.toLinearMap)
  have hObs' : Function.Surjective obs := hObs
  have hTop : obs.range = ⊤ := LinearMap.range_eq_top.mpr hObs'
  have hr : Module.finrank k obs.range = 2 := by rw [hTop,finrank_top,hUnit₁]
  obtain ⟨B₀,hVF,hBFin,hMem,hSum,_,_,_⟩ := hRank
  have hSum' : Module.finrank k B₀ + Module.finrank k obs.range = 6 := hSum
  have hFour : Module.finrank k B₀ = 4 := by omega
  exact ⟨B₀,hVF,hBFin,hMem,hFour⟩

end
end EPI.NativeProjectedClosedJet
