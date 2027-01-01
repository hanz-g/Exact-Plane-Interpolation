import EPIPaperICommonLineCoverChooseHorizontal

/-! I, §7.5. Restrict a marked frame on the coherent family and both of its fibre bases to a smaller affine neighbourhood. -/

namespace EPI.FastChain.LineCover
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti TauCeti.AlgebraicGeometry EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.TwoWeights.BinaryFrame.Presented
open scoped AlgebraicGeometry TensorProduct
universe u
variable {X Y C : Scheme.{u}} {U : X.Opens} {V : X.Modules}
    {m : ℕ} {w : ℕ → ℕ} {g : Y ⟶ X} {i : C ⟶ X}
variable {O : X.Opens} {ι : Type} {T : X.Modules}
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)

section
/-! On any smaller affine open the sections of an affine frame are still a basis for every quasicoherent sheaf. -/
theorem frame_subopen [V.IsQuasicoherent] (j : O ⟶ U)
    (h : IsAffineOpen U) (k : IsAffineOpen O) (A : Frame V U ι) :
    ∃ B : Frame V O ι, ∀ r, shrink V j (A r) = B r := by
  let : Algebra Γ(X,U) Γ(X,O) := (baseMap j).toAlgebra
  let : Module Γ(X,U) Γ(V,O) := Module.compHom _ (algebraMap Γ(X,U) Γ(X,O))
  have : IsScalarTower Γ(X,U) Γ(X,O) Γ(V,O) := .of_algebraMap_smul fun _ _ => rfl
  have e := V.isBaseChange_sectionsRestrictionLinearMap h k j.le (fun _ => rfl)
  let A₀ : Module.Basis ι Γ(X,U) Γ(V,U) := A
  let B₀ : Module.Basis ι Γ(X,O) Γ(V,O) := e.basis A₀
  exact ⟨B₀,fun r => (e.basis_apply A₀ r).symm⟩

abbrev subchart (g : Y ⟶ X) (j : O ⟶ U) : (g ⁻¹ᵁ O) ⟶ (g ⁻¹ᵁ U) :=
  homOfLE (g.preimage_mono j.le)
end

section
/-! Restrict the relative basis compatibly with the two fibre identifications. -/
theorem RelativeFrame.subopen [V.IsQuasicoherent] (A : RelativeFrame g i V U m)
    (j : O ⟶ U) (h : IsAffineOpen O) (b : IsAffineOpen (g ⁻¹ᵁ O)) (c : IsAffineOpen (i ⁻¹ᵁ O)) :
    ∃ B : RelativeFrame g i V O m, (∀ r, shrink V j (A.frame r) = B.frame r) ∧
      (∀ r, shrink ((pullback g).obj V) (subchart g j) (A.generic r) = B.generic r) ∧
      (∀ r, shrink ((pullback i).obj V) (subchart i j) (A.closed r) = B.closed r) := by
  obtain ⟨F,t⟩ := frame_subopen j A.aff h A.frame
  obtain ⟨B,y⟩ := frame_subopen (subchart g j) A.gen b A.generic
  obtain ⟨C₀,z⟩ := frame_subopen (subchart i j) A.sp c A.closed
  refine ⟨⟨h,b,c,F,B,C₀,fun r => ?_,fun r => ?_⟩,t,y,z⟩
  · rw [← t]
    exact (sectionMap_shrink g j _).trans (by rw [A.lift_generic]; exact y r)
  rw [← t]
  exact (sectionMap_shrink i j _).trans (by rw [A.lift_closed]; exact z r)

theorem restrict_adapted {H : X.Modules} {l : LineFrame T U}
    {r : T ⟶ V} {p : V ⟶ H} {b : Pair V U} {c : Pair V O}
    (j : O ⟶ U) (h : Adapted r p l b) (e : ∀ a, shrink V j (b a) = c a) :
    Adapted r p (l.restrict j) c := by
  obtain ⟨w,t⟩ := h.projects
  have k : p.app U (b false) = 0 := h.kernel.ge (Submodule.subset_span rfl)
  refine adapted_of_basis (w.restrict j) ?_ ?_ ?_
  · exact (r.naturality_apply j l.section₀).trans (by rw [h.includes]; exact e false)
  · rw [←e]
    exact (p.naturality_apply j (b false)).trans (by rw [k,map_zero])
  rw [←e]
  exact (p.naturality_apply j (b true)).trans (congrArg (H.presheaf.map j.op) t)
end

end
end EPI.FastChain.LineCover
