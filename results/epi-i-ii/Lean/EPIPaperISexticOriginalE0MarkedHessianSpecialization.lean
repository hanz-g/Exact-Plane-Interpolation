import EPIPaperISexticOriginalY0MarkedFieldPoint
import EPIPaperISexticOriginalE0ClearedCoordinateReadback
import EPIPaperISexticOriginalHessianRoster
import EPIPaperISexticOriginalHessianReadback

/-! The Hessian of the original dehomogenized equation is nondegenerate at
the same ten K-valued marks on the original Y₀ open. The original residue
point, coefficient field and index order are unchanged. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalY0MarkedHessianDiscriminant_ne_zero (i : ActualE0PairIndex) :
    literalSexticActualHessianDiscriminant K
      (originalY0MarkedAffineRead K i (actualAffineImageJetCoord K 0))
      (originalY0MarkedAffineRead K i (actualAffineImageJetCoord K 1)) ≠ 0 := by
  let a : K := EPI.Roster.embed K (EPI.Roster.model.left i)
  let ha : IsUnit a :=
    EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i
  let r : AffineImageRing K →+* K := actualAffineImageParamRead K a ha
  let x : K := r (actualAffineImageJetCoord K 0)
  let y : K := r (actualAffineImageJetCoord K 1)
  have hr : originalY0MarkedAffineRead K i = r := rfl
  rw [hr]
  change literalSexticActualHessianDiscriminant K x y ≠ 0
  rw [literalSexticActualHessianDiscriminant_formula]
  let b : K := EPI.Roster.embed K (EPI.Roster.model.branch (false, i))
  have hb : b = a := rfl
  have hx : x*b = b^5+1 := by
    rw [hb]
    exact literalOriginalE0Read_BA_mul K a ha
  have hy : y*b^2 = 89*b^5+1 := by
    rw [hb]
    exact literalOriginalE0Read_CA_mul_sq K a ha
  exact literalOriginalHess_branchDiscriminant_ne_zero EPI.Roster.model (EPI.Roster.embed K)
    (EPI.Roster.embed_injective K) (false, i) x y hx hy

end EPIPaperISexticProj.E0AlgebraicSpecialization
