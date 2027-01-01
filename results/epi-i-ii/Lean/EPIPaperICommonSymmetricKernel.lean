import EPIPaperICommonSymmetricPredecessor

/-! Exact kernel statement for the weighted spaces in Paper I, §§3, 5 and 6. -/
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

theorem lift_iff (a : (ShortComplex.mk j q z).ShortExact) (L : InvertibleSheaf X)
    (s : Γ(symPow V (m+1) ⊗ L.obj,⊤)) :
    (project q (m+1) L.obj).app ⊤ s = 0 ↔
      ∃! t, (insert j m L.obj).app ⊤ t = s := by
  rw [lift_global a L s]
  let e := ((sectionsFunctor (⊤ : X.Opens)).mapIso (unite V m L.obj)).toLinearEquiv
  exact e.bijective.existsUnique_iff (p:=fun t => (mult j m L.obj).app ⊤ t = s)

theorem weighted_kernel (a : (ShortComplex.mk j q z).ShortExact) (L : InvertibleSheaf X)
    (I : X.IdealSheafData) {u : ℕ → ℕ} (d : Monotone u)
    (s : Γ(symPow V (m+1) ⊗ L.obj,⊤)) :
    ((project q (m+1) L.obj).app ⊤ s = 0 ∧ s ∈ weighted j q I u (m+1) L.obj) ↔
      ∃! t : Γ(symPow V m ⊗ L.obj,⊤),
        (insert j m L.obj).app ⊤ t = s ∧ t ∈ weighted j q I u m L.obj := by
  rw [lift_iff a L]
  constructor
  · rintro ⟨⟨t,rfl,k⟩,h⟩
    exact ⟨t,⟨rfl,(insert_iff a I d t).mp h⟩,fun r hr => k r hr.1⟩
  rintro ⟨t,⟨rfl,g⟩,k⟩
  have h := (insert_iff a I d t).mpr g
  refine ⟨⟨t,rfl,fun r hr => k r ⟨hr,(insert_iff a I d r).mp ?_⟩⟩,h⟩
  rwa [hr]

theorem weighted_bot (a : (ShortComplex.mk j q z).ShortExact) (L : InvertibleSheaf X)
    (I : X.IdealSheafData) {u : ℕ → ℕ} (d : Monotone u)
    (h : weighted j q I u m L.obj = ⊥) {s : Γ(symPow V (m+1) ⊗ L.obj,⊤)}
    (t : s ∈ weighted j q I u (m+1) L.obj)
    (r : (project q (m+1) L.obj).app ⊤ s = 0) : s = 0 := by
  obtain ⟨v,⟨rfl,w⟩,_⟩ := (weighted_kernel a L I d s).mp ⟨r,t⟩
  have hv := (Submodule.eq_bot_iff _).mp h v w
  rw [hv,map_zero]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
