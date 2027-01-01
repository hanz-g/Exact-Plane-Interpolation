import EPIPaperISexticOriginalY0MarkedStalkTransport
import EPIPaperISexticActualE0AlgebraicNonregular

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
theorem originalY0TenNonregular (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    Function.Injective (originalY0MarkedPoint K) ∧
      ∀ i, ¬ IsRegularLocalRing
        ((LiteralSexticQuotientProj K).presheaf.stalk (originalY0MarkedPoint K i)) :=
  ⟨originalY0MarkedPoint_injective K, fun i =>
    originalY0MarkedPoint_nonregular_of_affine K i (imagePoint_nonregular K i)⟩
end EPIPaperISexticProj.E0AlgebraicSpecialization
