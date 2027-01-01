import EPIPaperICommonSymmetricGlobal

/-! The top coefficient is the map induced by the quotient line, including the twisting factor. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

variable {j : D ⟶ V} {q : V ⟶ W}
variable {b : Pair V U} {b' : Pair V O}

variable [V.IsQuasicoherent]

variable [W.IsQuasicoherent]

def project (q : V ⟶ W) (m : ℕ) (T : X.Modules) :
    symPow V m ⊗ T ⟶ symPow W m ⊗ T := (nativeSymMap q m) ▷ T

theorem reconstruct (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame T U)
    (s : Γ(symPow V m ⊗ T,⊤)) :
    frame V h l m (write b m (coords h b l s)) =
      (symPow V m ⊗ T).presheaf.map U.leTop.op s :=
  (localForm h b l m).apply_symm_apply _

theorem project_at (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame T U)
    (s : Γ(symPow V m ⊗ T,⊤)) :
    (symPow W m ⊗ T).presheaf.map U.leTop.op ((project q m T).app ⊤ s) =
      frame W h l m (ModuleCat.symmetricPower.map ((sectionsFunctor U).map q) m
        (write b m (coords h b l s))) := by
  rw [← Hom.naturality_apply,← frame_map, reconstruct]
  rfl

theorem project_zero (h : IsAffineOpen U) {e : LineFrame D U} (a : Adapted j q e b)
    (l : LineFrame T U) (s : Γ(symPow V (m+1) ⊗ T,⊤)) :
    (symPow W (m+1) ⊗ T).presheaf.map U.leTop.op ((project q (m+1) T).app ⊤ s) = 0 ↔
      coords h b l s (Fin.last (m+1)) = 0 := by
  rw [project_at h b l s, LinearEquiv.map_eq_zero_iff,
    quotient_zero b _ a.onto a.kernel]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
