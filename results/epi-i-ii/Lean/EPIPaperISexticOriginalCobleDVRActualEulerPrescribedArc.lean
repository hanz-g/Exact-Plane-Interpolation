import EPIPaperISexticOriginalCobleDVRActualMarkedHessianArc
import EPIPaperISexticOriginalCobleActualEulerCoframeFieldScale
import EPIPaperISexticOriginalCobleActualEulerThreePoleData

/-! Assemble the literal Hessian/velocity functional and exact field-scale
on the original 20 branch indices. Gives one actual ordered DVR arc
with the prescribed scalars. No assertion that the scalars are already
the residues of a globally identified conormal Čech cocycle. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open scoped Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev branchScalePair (i : Fin 10) : K×K :=
  (originalCobleEulerCoframeFieldScale K (false,originalCobleFinTenOrder i),
    originalCobleEulerCoframeFieldScale K (true,originalCobleFinTenOrder i))

/-- The two rows are the actual branches from the same original mark;
the representative velocity is read as coefficient one of its actual arc. -/
def originalCobleDVRActualEulerBranchValue (v : Fin 10 → K × K) (j : ActualE0BranchIndex) : K :=
  let i := originalCobleFinTenOrder.symm j.2
  let h := originalCobleDVRActualMarkedHessian K i
  let s := branchScalePair K i
  let w := (PowerSeries.coeff 1 (originalCobleDVRMarkedArc K v i).1,
    PowerSeries.coeff 1 (originalCobleDVRMarkedArc K v i).2)
  let d := originalCobleMarkedHessianBranchValues K i h s w
  if j.1 then d.2 else d.1

theorem originalCobleDVRActualEulerBranchValue_surjective
    (χ : ActualE0BranchIndex → K) :
    ∃ v : Fin 10 → K × K, ∀ j, originalCobleDVRActualEulerBranchValue K v j = χ j := by
  let ρ := fun i : Fin 10 =>
    (χ (false,originalCobleFinTenOrder i),χ (true,originalCobleFinTenOrder i))
  obtain ⟨v,hv⟩ := originalCobleDVRMarkedArc_realizes_actual_Hessian_values K (branchScalePair K) ρ
    (fun i => originalCobleEulerCoframeFieldScale_ne_zero K (false,originalCobleFinTenOrder i))
    (fun i => originalCobleEulerCoframeFieldScale_ne_zero K (true,originalCobleFinTenOrder i))
  refine ⟨v,?_⟩
  rintro ⟨b,j⟩
  let i := originalCobleFinTenOrder.symm j
  have h : originalCobleFinTenOrder i = j := originalCobleFinTenOrder.apply_symm_apply j
  cases b
  · exact (congrArg (fun z : K×K => z.1) (hv i)).trans (congrArg (fun z => χ (false,z)) h)
  · exact (congrArg (fun z : K×K => z.2) (hv i)).trans (congrArg (fun z => χ (true,z)) h)

def originalCobleEulerThreePoleTarget (x y z : K) (j : ActualE0BranchIndex) : K :=
  if j = originalCobleEulerPoleIndex 0 then x
  else if j = originalCobleEulerPoleIndex 1 then y
  else if j = originalCobleEulerPoleIndex 2 then z else 0

theorem originalCobleDVRActualEulerPrescribedArc :
    ∃ (v : Fin 10 → K × K) (x y z : K),
      (∀ j, originalCobleDVRActualEulerBranchValue K v j = originalCobleEulerThreePoleTarget K x y z j) ∧
      x+y+z=0 ∧ originalCobleEulerPoleParameter K 0*x+originalCobleEulerPoleParameter K 1*y+
        originalCobleEulerPoleParameter K 2*z=1 ∧
      (originalCobleEulerPoleParameter K 0)^2*x+(originalCobleEulerPoleParameter K 1)^2*y+
        (originalCobleEulerPoleParameter K 2)^2*z=0 := by
  obtain ⟨x,y,z,h₀,h₁,h₂,_⟩ := originalCobleEulerPoleParameter_weighted_moments K
  obtain ⟨v,hv⟩ := originalCobleDVRActualEulerBranchValue_surjective K
    (originalCobleEulerThreePoleTarget K x y z)
  exact ⟨v,x,y,z,hv,h₀,h₁,h₂⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
