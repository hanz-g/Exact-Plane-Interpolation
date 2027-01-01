import BiranIIJointOrdinaryReducedMarks
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.Topology.KrullDimension.Basic

/-! II, §§2–3. A finite roster of ordinary rational points on the
actual smooth integral surface cannot fill it. The off-centre
nonemptiness required by the native official blowup comparison is
therefore automatic, not an extra geometric hypothesis. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_original_surface_off_finite_marks_nonempty
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [IsSeparated π] [SmoothOfRelativeDimension 2 π]
    {ι : Type w} [Fintype ι] (p : ι → (Spec (.of k) ⟶ Y))
    (hp : ∀ i, p i ≫ π = 𝟙 (Spec (.of k)))
    (inj : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k))) :
    (((⨅ i, (p i).ker : Y.IdealSheafData).support.compl) : Set ↥Y).Nonempty := by
  refine ⟨genericPoint Y,?_⟩
  change genericPoint Y ∉ ((⨅ i, (p i).ker : Y.IdealSheafData).support : Set Y)
  rw [marked_support π p hp inj]
  intro hη
  obtain ⟨i,hηi⟩ := Set.mem_iUnion.mp hη
  let _ : IsClosedImmersion (p i) := (p i).isClosedImmersion_of_comp_eq_id (hp i)
  have hClosed : IsClosed (Set.range (p i)) := (p i).isClosedEmbedding.isClosed_range
  have hall (x : Y) : x = p i (⊥ : PrimeSpectrum k) := by
    obtain ⟨z,hz⟩ := (genericPoint_specializes x).mem_closed hClosed hηi
    have hz₀ : z = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
    exact hz.symm.trans (congrArg (p i) hz₀)
  let _ : Subsingleton Y := ⟨fun x y => (hall x).trans (hall y).symm⟩
  have hZero : topologicalKrullDim Y = 0 := TauCeti.topologicalKrullDim_eq_zero_of_subsingleton
  have hDim := TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension π (n:=2)
  rw [hDim] at hZero
  exact (by decide : (2 : WithBot ℕ∞) ≠ 0) hZero

end
end BiranII.JointOrdinary
