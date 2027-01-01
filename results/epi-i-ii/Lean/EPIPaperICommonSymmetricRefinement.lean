import EPIPaperICommonSymmetricExtend

/-! Refine a chart without changing the distinguished vector, the chosen quotient lift, or the twist. -/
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

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]

variable {C A : Chart j q T} {P : X.Opens}

open EPI.Incidence.Coble.TwoWeights

omit [V.IsQuasicoherent] in
theorem first_unit (f : U ⟶ C.domain) :
    shrink V f (C.pair false) = j.app U (unitFrame U).section₀ := by
  rw [← C.good.includes]
  refine (Hom.naturality_apply j f _).symm.trans (congrArg (j.app U) ?_)
  exact map_one (X.presheaf.map f.op).hom

omit [V.IsQuasicoherent] in
theorem refine_pair (a : (ShortComplex.mk j q z).ShortExact)
    (f : U ⟶ C.domain) (h : IsAffineOpen U) :
    ∃ b : Pair V U, Adapted j q (unitFrame U) b ∧
      shrink V f (C.pair false) = b false ∧ shrink V f (C.pair true) = b true := by
  obtain ⟨w,k⟩ := C.good.projects
  have u : q.app U (shrink V f (C.pair true)) = (w.restrict f).section₀ :=
    (Hom.naturality_apply q f _).trans (congrArg (M.obj.presheaf.map f.op) k)
  obtain ⟨b,t,r⟩ := adapted a h (unitFrame U) (w.restrict f) _ u
  exact ⟨b,t,(first_unit (C:=C) f).trans t.includes,r.symm⟩

def Chart.value (C : Chart j q T) (v : Fin (m+1) → Γ(X,C.domain)) :=
  localForm C.affine C.pair C.twist m v

theorem restrict_value (f : U ⟶ C.domain) (h : IsAffineOpen U)
    {b : Pair V U} (p : shrink V f (C.pair false) = b false)
    (r : shrink V f (C.pair true) = b true) (v : Fin (m+1) → Γ(X,C.domain)) :
    (symPow V m ⊗ T).presheaf.map f.op (C.value v) =
      localForm h b (C.twist.restrict f) m (baseMap f ∘ v) := by
  have d := restrict_coordinates f C.affine h C.twist (C.twist.restrict f)
    C.pair b 1 1 0 (one_smul _ _).symm p (by rw [r,one_smul,zero_smul,add_zero]) v
  rwa [one_smul,shift_id] at d

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
