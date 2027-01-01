import BiranIINativeModuleEpiLocalSections

/-! Actual quotient sections on an affine arm have lifts on finitely many
nonempty literal principal opens of the same arm. Their defining
functions generate the actual affine section ring. -/
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace BiranII.NativeEpiFinitePrincipalCover
universe u
set_option autoImplicit false
noncomputable section

theorem actual_native_epi_finite_principal_lifts
    {X : Scheme.{u}} {M N : X.Modules} (g : M ⟶ N) [Epi g]
    (U : X.Opens) (hU : IsAffineOpen U) (s : Γ(N,U)) :
    ∃ (T : Finset U) (d : T → Γ(X,U))
      (v : ∀ i : T, Γ(M,X.basicOpen (d i))),
      (∀ i, d i ≠ 0) ∧
      Ideal.span (Set.range d) = ⊤ ∧
      U ≤ (⨆ i : T, X.basicOpen (d i)) ∧
      ∀ i, g.app (X.basicOpen (d i)) (v i) =
        N.presheaf.map (homOfLE (X.basicOpen_le (d i))).op s := by
  classical
  have hL (x : U) :=
    BiranII.NativeModuleEpiLocalSections.actual_native_epi_has_principal_section_lift
      g U hU s x x.property
  choose d v hx hv using hL
  have hAll : (U : Set X) ⊆ ⋃ x : U, (X.basicOpen (d x) : Set X) := by
    intro x h
    exact Set.mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩
  obtain ⟨T,hT⟩ := hU.isCompact.elim_finite_subcover
    (fun x : U => (X.basicOpen (d x) : Set X)) (fun _ => Opens.isOpen _) hAll
  let f : T → Γ(X,U) := fun i => d i.val
  have hCov : U ≤ ⨆ i : T, X.basicOpen (f i) := by
    intro x hxU
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hT hxU)
    obtain ⟨hiT,hxi⟩ := Set.mem_iUnion.mp hi
    exact Opens.mem_iSup.mpr ⟨⟨i,hiT⟩,hxi⟩
  have hSpan : Ideal.span (Set.range f) = ⊤ :=
    hU.self_le_iSup_basicOpen_iff.mp (hCov.trans (iSup_le (fun i : T =>
      le_iSup (fun q : Set.range f => X.basicOpen q.val) ⟨f i,⟨i,rfl⟩⟩)))
  refine ⟨T,f,fun i => v i.val,?_,hSpan,hCov,fun i => hv i.val⟩
  intro i hi
  have hx' : i.val.val ∈ X.basicOpen (f i) := hx i.val
  rw [hi,Scheme.basicOpen_zero] at hx'
  exact hx'

end
end BiranII.NativeEpiFinitePrincipalCover
