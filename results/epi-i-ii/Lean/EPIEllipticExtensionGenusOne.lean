import EPIEllipticExtensionSections

/-! For a nonsplit extension by the structure sheaf, the quotient has one section but none lifts except zero. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
variable {A B M N : X.Modules} {F : X.Modules ≌ X.Modules}
open TauCeti.AlgebraicGeometry
variable [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  [GeometricallyConnected (X ↘ Spec (.of K))]


theorem unit_dims (h : X.genus K = 1) :
    Module.finrank K (Cohomology (unitLine X) 0) = 1 ∧
    Module.finrank K (Cohomology (unitLine X) 1) = 1 := by
  let _ := (InvertibleSheaf.high_degree_hypotheses_of_smooth (k:=K) (X:=X)).choose
  have u : Module.finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) = 1 := h
  have k := Scheme.isField_globalSections_of_isReduced_of_connectedSpace X K
  have d := finrank_cohomology_zero_trivial_dvd_finrank_cohomology K k (InvertibleSheaf.trivial X).obj 1
  have eq (i : ℕ) :
      Module.finrank K (Cohomology (unitLine X) i) =
        Module.finrank K (Cohomology (InvertibleSheaf.trivial X).obj i) := by
    let f : Cohomology (unitLine X) i ≃ₗ[K] Cohomology (InvertibleSheaf.trivial X).obj i :=
      (trivialCohomologyBaseLinearEquiv K X i).symm
    exact f.finrank_eq
  exact ⟨(eq 0).trans (Nat.eq_one_of_dvd_one (dvd_trans d (dvd_of_eq u))),(eq 1).trans u⟩

theorem genus_one_extension (h : X.genus K = 1)
    (R : ExtRow (unitLine X) B) [R.E.IsQuasicoherent]
    (l : Module.finrank K (Cohomology B 0) = 1)
    (m : Subsingleton (B ⟶ unitLine X))
    (n : ¬ ∃ f : B ⟶ R.E, f ≫ R.p = 𝟙 B) :
    Subsingleton (Cohomology R.E 1) ∧ Function.Bijective (cohomologyδ R.short 0 1 rfl) ∧
    Function.Bijective (cohomologyMap R.i 0) ∧ Module.finrank K Γ(R.E,⊤) = 1 := by
  obtain ⟨b,e⟩ := unit_dims h
  have z := h1_nonsplit h b R m n
  obtain ⟨i,j⟩ := sections_from_subline R l e z
  let u := LinearEquiv.ofBijective (cohomologyMapBaseLinear K X R.i 0) j
  exact ⟨z,i,j,(cohomologyZeroBaseLinearEquiv K X R.E).symm.finrank_eq.trans
    (u.symm.finrank_eq.trans b)⟩

end
end EPI.ExtRow
