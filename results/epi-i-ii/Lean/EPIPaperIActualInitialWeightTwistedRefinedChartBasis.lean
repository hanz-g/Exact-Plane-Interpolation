import EPIPaperIActualInitialWeightPulledPowerMonomialBasis
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import BiranIINativeProjectionPureFrame
import BiranIINativePureSectionLinear

/-! Refining the actual weighted affine chart and twisting by the
actual line frame preserves the exact monomial basis, with both its
native numerator and the actual restriction map. No flatness or
basis assumption on the refined chart is used. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits Opposite RingTheory.Sequence
open EPIPaperI.ActualInitialWeightRees
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame
open BiranII.NativeProjectionPureFrame
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u
variable {X G : Scheme.{u}}

theorem actual_native_weighted_twisted_refined_chart_basis (j : G ⟶ X) [IsClosedImmersion j]
    (K : X.IdealSheafData) (U : X.affineOpens)
    (x t : Γ(X,U.val)) (ν m : ℕ) (hν : 0 < ν)
    (hreg : IsWeaklyRegular Γ(X,U.val) [x,t])
    (hK : K.ideal U = Ideal.span ({x,t^ν} : Set Γ(X,U.val)))
    (hJ : j.ker.ideal U = Ideal.span ({x,t} : Set Γ(X,U.val)))
    (L : G.Modules) (W : G.affineOpens) (hW : W.val ≤ j ⁻¹ᵁ U.val)
    (eL : SheafOfModules.unit W.val.toScheme.ringCatSheaf ≅ L.restrict W.val.ι) :
    let M := (Scheme.Modules.pullback j).obj (K^m).sheaf
    ∃ b : Module.Basis (Sym (Fin 2) m) Γ(G,W.val) Γ(siteTensor L M,W.val),
      ∀ f : Fin m → Fin 2, b (Sym.ofVector (List.Vector.ofFn f)) =
        pureSection L M W.val (ambientCompatibleFrameSection L W.val eL)
          (M.presheaf.map (homOfLE hW).op
            (j.pullbackSections (K^m).sheaf U.val
              (nativeWeightedReesNumerator K U.val m
                (fun i => nativeWeightedChartReesGenerator K U x t ν hK (f i))))) := by
  let M : G.Modules := (Scheme.Modules.pullback j).obj (K^m).sheaf
  let V := j ⁻¹ᵁ U.val
  let : M.IsQuasicoherent := by
    change ((Scheme.Modules.pullback j).obj (K^m).sheaf).IsQuasicoherent
    infer_instance
  obtain ⟨b0,hb0⟩ := actual_native_weighted_pulled_power_monomial_basis j K U x t ν m hν hreg hK hJ
  let : Algebra Γ(G,V) Γ(G,W.val) := (G.presheaf.map (homOfLE hW).op).hom.toAlgebra
  let : Module Γ(G,V) Γ(M,W.val) := Module.compHom _ (algebraMap Γ(G,V) Γ(G,W.val))
  let : IsScalarTower Γ(G,V) Γ(G,W.val) Γ(M,W.val) := IsScalarTower.of_compHom _ _ _
  have hA (r : Γ(G,V)) : algebraMap Γ(G,V) Γ(G,W.val) r =
      G.presheaf.map (homOfLE hW).op r := rfl
  have hbc := M.isBaseChange_sectionsRestrictionLinearMap (U.property.preimage j) W.property hW hA
  let b1 : Module.Basis (Sym (Fin 2) m) Γ(G,W.val) Γ(M,W.val) := hbc.basis b0
  let ell := ambientCompatibleFrameSection L W.val eL
  let D : Γ(M,W.val) →ₗ[Γ(G,W.val)] Γ(siteTensor L M,W.val) :=
    { toFun := fun z => pureSection L M W.val ell z
      map_add' := by
        intro a b
        exact BiranII.NativePureSectionLinear.actual_native_pure_add_right L M W.val ell a b
      map_smul' := by
        intro r z
        change pureSection L M W.val ell (r • z) = r • pureSection L M W.val ell z
        simpa only [one_smul,one_mul] using
          pureSection_smul_smul L M W.val (1 : Γ(G,W.val)) r ell z }
  let E := LinearEquiv.ofBijective D (actual_native_pure_frame_section_bijective W.val L M eL)
  let B := b1.map E
  refine ⟨B,?_⟩
  intro f
  let z := Sym.ofVector (List.Vector.ofFn f)
  have h₀ : b1 z = M.presheaf.map (homOfLE hW).op (b0 z) := hbc.basis_apply b0 z
  have h₁ : B z = E (b1 z) := Module.Basis.map_apply b1 E z
  exact h₁.trans ((congrArg E h₀).trans
    (congrArg (fun u : Γ(M,V) => pureSection L M W.val ell
      (M.presheaf.map (homOfLE hW).op u)) (hb0 f)))

end
end EPIPaperI.ActualInitialWeightIdeals
