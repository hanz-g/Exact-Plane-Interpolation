import EPIPaperICommonSymmetricPolynomialShift

/-! Triangular inclusions and exact local membership tests for twisted binary powers -/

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
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
open CategoryTheory.Limits
open AffineParameters
variable {R S : Type u} [CommRing R] [CommRing S]

section
/-! Triangular change of coordinates with possibly nonunit diagonal -/
/-- The first basis vector maps to r times the ambient one. Its power is complementary
to the index of the second vector. No division by r occurs. -/
def dilation (r : R) (m : ℕ) : (Fin (m+1) → R) →ₗ[R] (Fin (m+1) → R) where
  toFun x i := r^(m-i.val) * x i
  map_add' x y := by ext; exact mul_add _ _ _
  map_smul' c x := by ext; exact mul_left_comm _ _ _

theorem dilation_injective {r : R} (h : Function.Injective (fun x : R => r*x)) :
    Function.Injective (dilation r m) := by
  have p (n : ℕ) : Function.Injective (fun x : R => r^n*x) := by
    induction n with
    | zero => simp [Function.Injective]
    | succ n ih =>
      simp only [pow_succ',mul_assoc]
      exact h.comp ih
  intro x y e
  exact funext fun i => p (m-i.val) (congrFun e i)

theorem shear_inverse (z : R) (x : Fin (m+1) → R) :
    shear (-z) m (shear z m x) = x := by
  change shift 1 (-z) (shift 1 z x) = x
  rw [shift_comp,one_mul,one_mul,neg_add_cancel,shift_id]

theorem graph_form (φ : R →+* S) (t y : S) (r z : R) (x : Fin (m+1) → R) :
    form φ (φ r*t) (y+φ z*t) x =
      form φ t y (shear z m (dilation r m x)) := by
  change _ = form _ _ _ (shift _ _ _)
  rw [← form_change,map_one,one_mul,mul_comm t (φ z)]
  apply Finset.sum_congr rfl
  intro i _
  change _ = φ (r^(m-i.val)*x i) * _
  rw [map_mul,map_pow,mul_pow]
  ring
end

section
/-! Action of a triangular inclusion on the symmetric power in two frames -/
/-- A local triangular presentation. The diagonal need only be regular. -/
structure Triangle (g : V ⟶ W) (b : Pair V U) (c : Pair W U) (r z : Γ(X,U)) : Prop where
  regular : Function.Injective (fun x : Γ(X,U) => r * x)
  left : g.app U (b false) = r • c false
  right : g.app U (b true) = c true + z • c false

variable {g : V ⟶ W} {b : Pair V U} {c : Pair W U} {r z : Γ(X,U)}

theorem Triangle.write_map (a : Triangle g b c r z) (x : Fin (m+1) → Γ(X,U)) :
    ModuleCat.symmetricPower.map ((sectionsFunctor U).map g) m (write b m x) =
      write c m (shear z m (dilation r m x)) := by
  apply Subtype.ext
  let f := (sectionsFunctor U).map g
  have l : f (b false) = r • c false := a.left
  have t : f (b true) = c true + z • c false := a.right
  rw [ModuleCat.symmetricPower.coe_map_apply_eq_mapₛₗ]
  have e := map_val f.hom b x
  change SymmetricAlgebra.mapₛₗ f.hom _ =
    form _ (SymmetricAlgebra.ι _ _ (f (b false))) (SymmetricAlgebra.ι _ _ (f (b true))) x at e
  rw [l,t,map_add,_root_.map_smul,_root_.map_smul,Algebra.smul_def,Algebra.smul_def,graph_form] at e
  exact e.trans (write_val c _).symm
end

section
/-! Recovery and uniqueness of local preimages before imposing vanishing -/
variable {g : V ⟶ W} {b : Pair V U} {c : Pair W U} {r z : Γ(X,U)}
variable [V.IsQuasicoherent] [W.IsQuasicoherent]

theorem Triangle.forward (a : Triangle g b c r z) (h : IsAffineOpen U)
    (l : LineFrame T U) (m : ℕ) (x : Fin (m+1) → Γ(X,U)) :
    (project g m T).app U (localForm h b l m x) =
      localForm h c l m (shear z m (dilation r m x)) := by
  unfold localForm project
  rw [LinearEquiv.trans_apply,frame_map,a.write_map,LinearEquiv.trans_apply]

theorem Triangle.undo (a : Triangle g b c r z) (h : IsAffineOpen U)
    (l : LineFrame T U) (m : ℕ) (s : Γ(symPow V m ⊗ T,U)) :
    shear (-z) m ((localForm h c l m).symm ((project g m T).app U s)) =
      dilation r m ((localForm h b l m).symm s) := by
  obtain ⟨x,rfl⟩ := (localForm h b l m).surjective s
  rw [a.forward h l m,LinearEquiv.symm_apply_apply,shear_inverse,LinearEquiv.symm_apply_apply]

theorem Triangle.monic (a : Triangle g b c r z) (h : IsAffineOpen U)
    (l : LineFrame T U) (m : ℕ) :
    Function.Injective ((project g m T).app U) := by
  intro x y e
  apply (localForm h b l m).symm.injective
  apply dilation_injective a.regular
  rw [← a.undo h l m,← a.undo h l m,e]
end

section
/-! A fixed divisibility submodule detects local weighted lifts -/
variable {g : V ⟶ W} {b : Pair V U} {c : Pair W U} {r z : Γ(X,U)}
variable [V.IsQuasicoherent] [W.IsQuasicoherent]

theorem Triangle.test (a : Triangle g b c r z) (h : IsAffineOpen U)
    (l : LineFrame T U) (I : X.IdealSheafData) (u : ℕ → ℕ) (s : Γ(symPow W m ⊗ T,⊤)) :
    shear (-z) m (coords h c l s) ∈ (flag (I.ideal ⟨U,h⟩) u m).map (dilation r m) ↔
      ∃ y : Γ(symPow V m ⊗ T,U),
        (project g m T).app U y = (symPow W m ⊗ T).presheaf.map U.leTop.op s ∧
        (localForm h b l m).symm y ∈ flag (I.ideal ⟨U,h⟩) u m := by
  constructor
  · rintro ⟨x,hx,e⟩
    refine ⟨localForm h b l m x,?_,by rwa [LinearEquiv.symm_apply_apply]⟩
    rw [a.forward h l m,e]
    have v := shear_inverse (-z) (coords h c l s)
    rw [neg_neg] at v
    rw [v]
    exact (localForm h c l m).apply_symm_apply _
  rintro ⟨y,e,hy⟩
  refine ⟨_,hy,?_⟩
  unfold coords
  rw [← e,a.undo h l m]
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
