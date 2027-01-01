import BiranIINativeMarkedThickLineFlasque
import BiranIINativeWeightedTupleLineFlasque
import BiranIINativeClosedIdealLineExact
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.Topology.Sheaves.Flasque.Basic

/-! Higher cohomology of the literal finite selected marked base
weighted ideal line. The actual closed marks and pairwise disjoint
supports suffice; no independent affine own-chart roster is needed.
This is the exact selected finite-subset version needed by the
canonical Biran vertical Esel and its actual Ksel. -/
namespace BiranII.NativeFiniteClosedMarkedBaseHigherCohomology
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeClosedIdealLineExact BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeMarkedThickLineFlasque BiranII.NativeWeightedTupleLineFlasque
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_finite_closed_marked_base_higher_cohomology
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k))
    {ι : Type v} (s : Finset ι)
    (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hClosed : ∀ a, IsClosedImmersion (p a))
    (hd : Pairwise (fun a b => Disjoint (((p a).ker).support : Set ↥Y)
      (((p b).ker).support : Set ↥Y)))
    (w : ι → ℕ) (K : Y.IdealSheafData) (hK : K = ∏ a ∈ s, (p a).ker ^ w a)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) (n : ℕ) :
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    ∃ e : Cohomology (siteTensor D₀ K.sheaf) (n+2) ≃ₗ[k] Cohomology D₀ (n+2),
      ∀ x, e x = cohomologyMapBaseLinear k Y (nativeIdealLineMultiplication K D₀) (n+2) x := by
  intro overY
  let _ : ∀ a, IsClosedImmersion (p a) := hClosed
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  obtain ⟨hz,hS⟩ := actual_native_closed_ideal_line_shortExact K D₀ hD₀
  let S := ShortComplex.mk (nativeIdealLineMultiplication K D₀)
    (nativePushPullLineUnit K.subschemeι D₀) hz
  have hS₀ : S.ShortExact := hS
  have hF : S.X₃.presheaf.IsFlasque :=
    actual_native_weighted_tuple_line_isFlasque s (fun a => (p a).ker) w K hK hd D₀ hD₀
      (fun a => actual_native_marked_thick_line_isFlasque (p a.val) (w a.val) D₀)
  let _ : TopCat.Presheaf.IsFlasque
      ((SheafOfModules.toSheaf Y.ringCatSheaf).obj S.X₃).obj := hF
  have h0 : Subsingleton (Cohomology S.X₃ (n+1)) :=
    TauCeti.Topology.subsingleton_H_succ_of_isFlasque (X := Y.toTopCat)
      ((SheafOfModules.toSheaf Y.ringCatSheaf).obj S.X₃) n
  have h1 : Subsingleton (Cohomology S.X₃ (n+2)) :=
    TauCeti.Topology.subsingleton_H_succ_of_isFlasque (X := Y.toTopCat)
      ((SheafOfModules.toSheaf Y.ringCatSheaf).obj S.X₃) (n+1)
  let f := cohomologyMapBaseLinear k Y S.f (n+2)
  have hf : Function.Bijective f := by
    simpa only [f,coe_cohomologyMapBaseLinear] using
      (cohomologyMap_f_bijective hS₀ (n+1) (n+2) rfl h0 h1)
  exact ⟨LinearEquiv.ofBijective f hf, fun x => rfl⟩

end
end BiranII.NativeFiniteClosedMarkedBaseHigherCohomology
