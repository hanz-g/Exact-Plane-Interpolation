import EPIPaperICommonSymmetricRestriction

/-! Restriction of twisted sections in the two chosen frames, with the line bundle transition and the affine shift both visible. -/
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
variable {X : Scheme.{u}} {D V W T : X.Modules} [V.IsQuasicoherent] [W.IsQuasicoherent]
variable {U O : X.Opens} {m : ℕ}

theorem twisted_scale (h : IsAffineOpen U) (e e' : LineFrame T U)
    (a : Γ(X,U)) (r : e.section₀ = a • e'.section₀) (b : Pair V U)
    (v : Fin (m+1) → Γ(X,U)) :
    localForm h b e m v = localForm h b e' m (a • v) := by
  change frame V h e m (write b m v) = _
  rw [_root_.map_smul (localForm h b e' m)]
  change _ = a • frame V h e' m (write b m v)
  rw [frame_eq,frame_eq,r,tmulRight_smul]

theorem restrict_coordinates (f : O ⟶ U) (h : IsAffineOpen U) (k : IsAffineOpen O)
    (e : LineFrame T U) (e' : LineFrame T O)
    (b : Pair V U) (b' : Pair V O)
    (a c z : Γ(X,O)) (r : (e.restrict f).section₀ = a • e'.section₀)
    (p : shrink V f (b false) = b' false)
    (q : shrink V f (b true) = c • b' true + z • b' false)
    (v : Fin (m+1) → Γ(X,U)) :
    (symPow V m ⊗ T).presheaf.map f.op (localForm h b e m v) =
      localForm k b' e' m (a • shift c z (baseMap f ∘ v)) := by
  exact (restrict_frame (V:=V) f h k e m (write b m v)).trans
    ((congrArg (frame V k (e.restrict f) m) (transfer (shrink V f) b b' c z p q v)).trans
      (twisted_scale k (e.restrict f) e' a r b' (shift c z (baseMap f ∘ v))))

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
