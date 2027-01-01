import EPIPaperIActualInitialWeightIdealLayerMap

/-! Affine tests on representatives for an isomorphism of quotients of actual ideal sheaves. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits RingTheory.Sequence
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {X : Scheme.{u}} {ι : Type v} {A B A' B' : X.IdealSheafData}

variable (hA : A' ≤ A) (hB : B' ≤ B) (t : Γ(X,⊤)) (r : ℕ)

variable {hA hB t r} {ψ : modLayer hA ⟶ modLayer hB} (p : Reads hA hB t r ψ)
  (U : X.affineOpens)


abbrev make (A : X.IdealSheafData) (V : X.affineOpens) (x : Γ(X,V.val)) (h : x ∈ A.ideal V) :=
  A.sectionMk (U:=V.val) x (by rw [A.sections_eq_ideal]; exact h)

theorem equal_layer (hA : A' ≤ A) (s t : Γ(A.sheaf,U.val)) :
    (readLayer hA).app U.val s = (readLayer hA).app U.val t ↔
      underlying A U.val s - underlying A U.val t ∈ A'.ideal U := by
  have k := (affine_layer hA U).2 (s - t)
  have v : underlying A U.val (s-t) = underlying A U.val s - underlying A U.val t :=
    _root_.map_sub (A.sheafι.app U.val).hom s t
  refine sub_eq_zero.symm.trans ?_
  exact (congrArg (· = 0) (_root_.map_sub ((readLayer hA).app U.val).hom s t).symm).to_iff.trans
    (k.trans (congrArg (· ∈ A'.ideal U) v).to_iff)

include p in
theorem Reads.injective
    (f : ∀ y ∈ A.ideal U, scalarAt t r U.val * y ∈ B.ideal U)
    (k : ∀ y, scalarAt t r U.val * y ∈ B'.ideal U → y ∈ A'.ideal U) :
    Function.Injective (ψ.app U.val) := by
  intro x y e
  obtain ⟨a,rfl⟩ := (affine_layer hA U).1 x
  obtain ⟨b,rfl⟩ := (affine_layer hA U).1 y
  let g (s : Γ(A.sheaf,U.val)) := make B U _ (f _ (affine_mem (A:=A) U s))
  have a₁ := p U.val a (g a) rfl
  have b₁ := p U.val b (g b) rfl
  apply (equal_layer U hA a b).mpr
  apply k
  rw [mul_sub]
  exact (equal_layer U hB _ _).mp (a₁.symm.trans (e.trans b₁))

include p in
theorem Reads.surjective
    (f : ∀ y ∈ A.ideal U, scalarAt t r U.val * y ∈ B.ideal U)
    (l : ∀ y ∈ B.ideal U, ∃ z ∈ A.ideal U, y - scalarAt t r U.val * z ∈ B'.ideal U) :
    Function.Surjective (ψ.app U.val) := by
  intro x
  obtain ⟨b,rfl⟩ := (affine_layer hB U).1 x
  obtain ⟨y,z,k⟩ := l _ (affine_mem (A:=B) U b)
  let g := make B U _ (f y z)
  exact ⟨_,(p U.val (make A U y z) g rfl).trans ((equal_layer U hB b g).mpr k).symm⟩

end
end EPIPaperI.ActualInitialWeightIdeals
