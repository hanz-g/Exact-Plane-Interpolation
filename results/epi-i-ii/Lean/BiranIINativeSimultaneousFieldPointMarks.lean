import BiranIINativeCountableAffineStage
import BiranIINativeAffineFieldPointCountableFactor
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.Data.Set.Countable

/-! Simultaneous descent of actual field-valued marks on a finite-type
scheme over the same affine countable stage. Actual affine charts of
the fixed stage are chosen at the original marks. A single coefficient
subfield is selected only after collecting every original chart image.
No independent coefficient fields or replacement marked scheme occur. -/
namespace BiranII.NativeSimultaneousFieldPointMarks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_simultaneous_field_point_mark_factor
    (K : Type u) [Field K] [IsAlgClosed K]
    {S Z : Scheme.{u}} [IsAffine S] [Countable Γ(S,⊤)]
    (pA : Z ⟶ S) [LocallyOfFiniteType pA] (b : Spec (.of K) ⟶ S)
    (ι : Type w) [Finite ι] (r : ι → (Spec (.of K) ⟶ Z))
    (hr : ∀ i, r i ≫ pA = b) (s : Set K) (hs : s.Countable) :
    ∃ (U : ι → Z.Opens) (hU : ∀ i, IsAffineOpen (U i))
        (φ : ∀ i, Γ(Z,U i) ⟶ CommRingCat.of K)
        (k₀ : Subfield K) (hφ : ∀ i (x : Γ(Z,U i)), (φ i).hom x ∈ k₀)
        (g : Spec (.of k₀) ⟶ S) (r₀ : ι → (Spec (.of k₀) ⟶ Z)),
      Countable k₀ ∧ IsAlgClosed k₀ ∧ s ⊆ (k₀ : Set K) ∧
      (∀ i, Spec.map (φ i) ≫ (hU i).fromSpec = r i) ∧
      (∀ i, r₀ i = Spec.map (CommRingCat.ofHom ((φ i).hom.codRestrict k₀ (hφ i))) ≫
        (hU i).fromSpec) ∧
      Spec.map (CommRingCat.ofHom k₀.subtype) ≫ g = b ∧
      (∀ i, r₀ i ≫ pA = g) ∧
      (∀ i, Spec.map (CommRingCat.ofHom k₀.subtype) ≫ r₀ i = r i) := by
  classical
  let x₀ : ↥(Spec (CommRingCat.of K)) := IsLocalRing.closedPoint K
  have hCharts : ∀ i, ∃ U : Z.Opens, IsAffineOpen U ∧ r i x₀ ∈ U := by
    intro i
    obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset
      (show r i x₀ ∈ (⊤ : Z.Opens) from trivial)
    exact ⟨U,hU,hx⟩
  choose U hU hMem using hCharts
  have hRange (i : ι) : Set.range (r i) ⊆ Set.range (hU i).fromSpec := by
    rw [(hU i).range_fromSpec]
    rintro _ ⟨x,rfl⟩
    have hx : x = x₀ := Subsingleton.elim _ _
    rw [hx]
    exact hMem i
  let l (i : ι) : Spec (.of K) ⟶ Spec Γ(Z,U i) :=
    IsOpenImmersion.lift (hU i).fromSpec (r i) (hRange i)
  let φ (i : ι) : Γ(Z,U i) ⟶ CommRingCat.of K := Spec.preimage (l i)
  have hRead (i : ι) : Spec.map (φ i) ≫ (hU i).fromSpec = r i := by
    change Spec.map (Spec.preimage (l i)) ≫ (hU i).fromSpec = r i
    rw [Spec.map_preimage]
    exact IsOpenImmersion.lift_fac (hU i).fromSpec (r i) (hRange i)
  let p' : Z ⟶ Spec Γ(S,⊤) := pA ≫ S.isoSpec.hom
  let _ : LocallyOfFiniteType p' :=
    inferInstanceAs (LocallyOfFiniteType (pA ≫ S.isoSpec.hom))
  have hCount (i : ι) : Countable Γ(Z,U i) :=
    BiranII.NativeCountableAffineStage.actual_native_affine_open_sections_countable
      (Γ(S,⊤)) p' (U i) (hU i)
  let sAll : Set K := s ∪ ⋃ i, Set.range (fun x : Γ(Z,U i) => (φ i).hom x)
  have hsAll : sAll.Countable := hs.union (Set.countable_iUnion (fun i => by
    let _ : Countable Γ(Z,U i) := hCount i
    exact Set.countable_range (fun x : Γ(Z,U i) => (φ i).hom x)))
  obtain ⟨_,k₀,_,g,hCount₀,hClosed,hAll,_,_,_,_,hBase⟩ :=
    BiranII.NativeAffineFieldPointCountableFactor.actual_native_affine_field_point_countable_factor
      K b sAll hsAll
  have hs₀ : s ⊆ (k₀ : Set K) := fun _ hx => hAll (Set.mem_union_left _ hx)
  have hφ (i : ι) (x : Γ(Z,U i)) : (φ i).hom x ∈ k₀ :=
    hAll (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i,⟨x,rfl⟩⟩))
  let ψ (i : ι) : Γ(Z,U i) ⟶ CommRingCat.of k₀ :=
    CommRingCat.ofHom ((φ i).hom.codRestrict k₀ (hφ i))
  let τ : CommRingCat.of k₀ ⟶ CommRingCat.of K := CommRingCat.ofHom k₀.subtype
  let ν : Spec (.of K) ⟶ Spec (.of k₀) := Spec.map τ
  let r₀ (i : ι) : Spec (.of k₀) ⟶ Z := Spec.map (ψ i) ≫ (hU i).fromSpec
  have hψ (i : ι) : ψ i ≫ τ = φ i := by
    apply CommRingCat.hom_ext
    change k₀.subtype.comp ((φ i).hom.codRestrict k₀ (hφ i)) = (φ i).hom
    exact RingHom.ext fun _ => rfl
  have hLift (i : ι) : ν ≫ r₀ i = r i := by
    change Spec.map τ ≫ (Spec.map (ψ i) ≫ (hU i).fromSpec) = r i
    calc
      _ = (Spec.map τ ≫ Spec.map (ψ i)) ≫ (hU i).fromSpec := (Category.assoc _ _ _).symm
      _ = Spec.map (ψ i ≫ τ) ≫ (hU i).fromSpec := by rw [Spec.map_comp]
      _ = Spec.map (φ i) ≫ (hU i).fromSpec := congrArg
        (fun a : Γ(Z,U i) ⟶ CommRingCat.of K => Spec.map a ≫ (hU i).fromSpec) (hψ i)
      _ = _ := hRead i
  let _ : Surjective ν := inferInstance
  let _ : Flat ν := by
    change Flat (Spec.map (CommRingCat.ofHom k₀.subtype))
    apply Flat.SpecMap_iff.mpr
    change (k₀.subtype : k₀ →+* K).Flat
    let _ : Algebra k₀ K := k₀.subtype.toAlgebra
    change Module.Flat k₀ K
    infer_instance
  let _ : Epi ν := Flat.epi_of_flat_of_surjective ν
  have hRel (i : ι) : r₀ i ≫ pA = g := by
    apply (cancel_epi ν).1
    calc
      ν ≫ (r₀ i ≫ pA) = (ν ≫ r₀ i) ≫ pA := (Category.assoc _ _ _).symm
      _ = r i ≫ pA := congrArg (fun f : Spec (.of K) ⟶ Z => f ≫ pA) (hLift i)
      _ = b := hr i
      _ = ν ≫ g := hBase.symm
  exact ⟨U,hU,φ,k₀,hφ,g,r₀,hCount₀,hClosed,hs₀,hRead,fun _ => rfl,hBase,hRel,hLift⟩

end
end BiranII.NativeSimultaneousFieldPointMarks
