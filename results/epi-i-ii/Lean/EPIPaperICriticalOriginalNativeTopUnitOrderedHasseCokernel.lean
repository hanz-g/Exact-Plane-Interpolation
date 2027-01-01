import EPIPaperICriticalOriginalWeightedNativeTopUnitOrderedCokernel
import EPIPaperICriticalOriginalOrderedFatPointCokernelToHasse

/-! The actual full-DVR native weighted q cokernel in the paper's
original labelled Hasse rows. Each quotient was constructed before this
composition, with the actual base action. -/
namespace EPIPaperI.CriticalOriginalNativeTopUnitOrderedHasseCokernel
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalOriginalWeightedNativeTopUnitOrderedCokernel
open EPIPaperI.CriticalOriginalOrderedFatPointCokernelToHasse
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

def actualNativeTopUnitOrderedHasseCokernel (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (D : ℕ) :=
  (actualWeightedNativeTopUnitOrderedCokernel p hp n D).trans
    (actualOrderedFatPointCokernelToHasse p n D)

end
end EPIPaperI.CriticalOriginalNativeTopUnitOrderedHasseCokernel
