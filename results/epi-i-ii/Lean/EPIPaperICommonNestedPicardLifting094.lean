import EPIPaperICommonNefPlaneCoordinates093

/-! I 2.6. The marking lifts all Picard classes. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X Y : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Passing from the marked generators to all signed classes. -/
variable {ι : Type*} [Fintype ι]

/-- The hyperplane and the negative total exceptional classes
suffice, with the signs of the manuscript. -/
theorem signed_coordinates (d : ℤ) (m : ι → ℤ) :
    (d,m) = d • ((1,0) : ℤ × (ι → ℤ)) +
      ∑ i, m i • ((0,Pi.single i 1) : ℤ × (ι → ℤ)) := by
  classical
  ext j
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum,Finset.sum_apply,Pi.single_apply]

theorem generators_onto {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (C : (ℤ × (ι → ℤ)) →+ B) (onto : Function.Surjective C)
    (h : C (1,0) ∈ f.range) (e : ∀ i, C (0,Pi.single i 1) ∈ f.range) :
    Function.Surjective f := by
  intro x
  obtain ⟨⟨d,m⟩,rfl⟩ := onto x
  change C (d,m) ∈ f.range
  rw [signed_coordinates d m,map_add,map_zsmul,map_sum]
  exact f.range.add_mem (f.range.zsmul_mem h _)
    (f.range.sum_mem fun i _ => by rw [map_zsmul]; exact f.range.zsmul_mem (e i) _)
end

section
/-! Paper I, Proposition 2.6. Extension of all curves from a marking. -/
variable {ι : Type*} [Fintype ι] {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable (r : X ⟶ Y) (D : PlaneData K ι X)

/-- Only the marking, with negative exceptional generators, is required. -/
def markedLines : Prop :=
  (∃ H : LineBundleClass Y, LineBundleClass.pullback r H = signedClass D 1 0) ∧
    ∀ i : ι, ∃ E : LineBundleClass Y,
      LineBundleClass.pullback r E = signedClass D 0 (Pi.single i 1)

def picRestriction : Additive (LineBundleClass Y) →+ Additive (LineBundleClass X) where
  toFun x := Additive.ofMul (LineBundleClass.pullback r x.toMul)
  map_zero' := congrArg Additive.ofMul (map_one (LineBundleClass.pullbackHom r))
  map_add' x y := congrArg Additive.ofMul (map_mul (LineBundleClass.pullbackHom r) x.toMul y.toMul)

theorem marked_surjective (h : markedLines r D) : Function.Surjective (picRestriction r) := by
  apply generators_onto _ D.classes D.onto
  · obtain ⟨H,q⟩ := h.1
    exact ⟨Additive.ofMul H,congrArg Additive.ofMul q⟩
  · intro i
    obtain ⟨E,q⟩ := h.2 i
    exact ⟨Additive.ofMul E,congrArg Additive.ofMul q⟩

theorem marked_extension (h : markedLines r D) (L : InvertibleSheaf X) :
    ∃ N : InvertibleSheaf Y, Nonempty (L.obj ≅ (Scheme.Modules.pullback r).obj N.obj) := by
  obtain ⟨x,hx⟩ := marked_surjective r D h (Additive.ofMul (mk L))
  obtain ⟨N,hN⟩ := mk_surjective x.toMul
  change LineBundleClass.pullback r x.toMul = mk L at hx
  rw [← hN,LineBundleClass.pullback_mk] at hx
  exact ⟨N,mk_eq_mk_iff.mp hx.symm⟩
end

end
end EPI.Incidence.NormalDirections.Nested
