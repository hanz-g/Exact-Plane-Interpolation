import BiranIIWeightedRestrictionRankFromJetEquivalences
import BiranIINativePushforwardGlobalSectionsCokernel
import BiranIINativeClosedLineDiagram

/-! On the literal native line L and the genuine attaching closed subscheme V(D), the unit
restriction image has the exact jet count. This step needs no derived library. Its cokernel is
still the specified marked jet cokernel, not asserted to be H¹ without the separate geometric
derived comparison. -/
namespace BiranII.NativeAttachingRestrictionJetRank
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeClosedLineDiagram
open BiranII.WeightedRestrictionRankFromJetEquivalences
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable {ι : Type v} [Fintype ι]

theorem actual_native_attaching_restriction_jet_rank
    (L Lminus : X.Modules) (D : X.IdealSheafData)
    (n : ι → ℕ) (p : ι → k × k) (ki : ℕ)
    (eV : Γ(L,⊤) ≃ₗ[k] LinearMap.ker (BiranII.atSites n p (ki+1)))
    (eK : Γ(Lminus,⊤) ≃ₗ[k] LinearMap.ker
      (nativeActualGroundSectionsMap k (nativePushPullLineUnit D.subschemeι L)))
    (hBeta : 0 < ki → Nonempty (Γ(Lminus,⊤) ≃ₗ[k] LinearMap.ker (BiranII.atSites n p ki)))
    (hZero : ki = 0 → Subsingleton Γ(Lminus,⊤)) :
    let res := nativeActualGroundSectionsMap k (nativePushPullLineUnit D.subschemeι L)
    (0 < ki → Nonempty (LinearMap.ker res ≃ₗ[k] LinearMap.ker (BiranII.atSites n p ki))) ∧
    (ki = 0 → Subsingleton (LinearMap.ker res)) ∧
    Module.finrank k (LinearMap.range res) + Module.finrank k Γ(Lminus,⊤) + BiranII.jetLength n =
      BiranII.tri (ki+1) + Module.finrank k
        (BiranII.Targets k n ⧸ LinearMap.range (BiranII.atSites n p (ki+1))) := by
  intro res
  refine ⟨?_,?_,?_⟩
  · intro hk
    obtain ⟨e⟩ := hBeta hk
    exact ⟨eK.symm.trans e⟩
  · intro hk
    let _ : Subsingleton Γ(Lminus,⊤) := hZero hk
    exact ⟨fun x y => eK.symm.injective (Subsingleton.elim (eK.symm x) (eK.symm y))⟩
  · exact actual_restriction_rank_from_marked_jet_equivalences res n p (ki+1) eV eK
      (LinearEquiv.refl k _)

end
end BiranII.NativeAttachingRestrictionJetRank
