import BiranIIJointInterpolationResult
import BiranIIJointFramedRoster
import BiranIIOriginalPhysicalSelectedFamilyGenericInterpolationUpper

/-! Paper II (3.1). The input consists only of the original smooth proper
    surface, marked points, cofinally framed line, weights and plane points.
    The coordinate systems, first centre, vertical data, generic witness,
    subset maximum and dense configuration open are constructed. -/
namespace BiranII.JointGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineParameterOpen BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalPhysicalSelectedFamilyGenericInterpolationUpper
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
universe u
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {Y : Scheme.{u}} [IsIntegral Y]
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {Marks : ι → Type u}
variable [Finite (Σ i, Marks i)] [DecidableEq (Σ i, Marks i)]

theorem original_surface_interpolation
    (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (distinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (P₀ : ∀ i, Marks i → k × k) (hP₀ : ∀ i, Function.Injective (P₀ i))
    (sH : Finset (Σ i, Marks i)) (nH : (Σ i, Marks i) → ℕ) (nV : ι → ℕ)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (hFinite : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩; Module.Finite k Γ(D₀,⊤)) :
    originalInterpolationResult π p P₀ sH nH nV D₀ := by
  classical
  obtain ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEt,hKer,⟨e⟩⟩ :=
    framed_charts π p hbase D₀ hD₀ distinct
  let _ : ∀ i, Algebra k (A i) := alg
  let _ : ∀ i, IsOpenImmersion (v i) := hOpen
  let _ : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom)) := hEt
  let I := ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker
  exact joint_of_actual_upper π p hbase (fun i => A i) v hv I rfl avoid owns
    inferInstance coord hKer P₀ hP₀ sH nH nV D₀ hD₀ hFinite e
    (actual_original_physical_selected_family_generic_interpolation_upper
      π p hbase (fun i => A i) v hv I rfl avoid owns
      inferInstance coord hKer P₀ hP₀ sH nH nV D₀ hD₀ hFinite)

end
end BiranII.JointGluing
