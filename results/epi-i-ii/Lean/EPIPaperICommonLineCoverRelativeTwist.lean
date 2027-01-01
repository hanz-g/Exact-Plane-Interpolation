import EPIPaperICommonLineCoverMarkedTensor

/-! I, §§7–8. Tensor the frame on the total marked open. The two induced bases are still the cubic change of basis on the closed fibre and the adapted binary presentation on the generic fibre. -/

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
variable {T : X.Modules} {ι : Type}
open EPI.Incidence.Coble.TwoWeights.Lift (together)

section
/-! I, §§7–8. A single extra line frame on the total marked chart transports both fibre bases. -/
abbrev tensorFibre (g : Y ⟶ X) (V T : X.Modules) :
    (pullback g).obj (V ⊗ T) ≅ (pullback g).obj V ⊗ (pullback g).obj T :=
  (CategoryTheory.Functor.Monoidal.μIso (pullback g) V T).symm

def moveSections (g : Y ⟶ X) (V : X.Modules) (e : LineFrame T U) :
    (sectionsFunctor (g ⁻¹ᵁ U)).obj ((pullback g).obj V) ≃ₗ[Γ(Y,g ⁻¹ᵁ U)]
      (sectionsFunctor (g ⁻¹ᵁ U)).obj ((pullback g).obj (V ⊗ T)) :=
  (tensorSections _ (e.onPreimage g)).trans
    (((sectionsFunctor (g ⁻¹ᵁ U)).mapIso (tensorFibre g V T)).toLinearEquiv.symm)

theorem moved_section (e : LineFrame T U)
    (x : Γ((pullback g).obj V,g ⁻¹ᵁ U)) :
    (tensorFibre g V T).hom.app (g ⁻¹ᵁ U) (moveSections g V e x) =
      tmulRight ((pullback g).obj V) (g.pullbackSections T U e.section₀) x :=
  (((sectionsFunctor (g ⁻¹ᵁ U)).mapIso (tensorFibre g V T)).toLinearEquiv.apply_symm_apply
    (tensorSections _ (e.onPreimage g) x))

theorem move_fibre (e : LineFrame T U) (s : Γ(V,U)) :
    sectionMap g (V ⊗ T) U (tensorSections V e s) =
      moveSections g V e (sectionMap g V U s) := by
  apply ((sectionsFunctor (g ⁻¹ᵁ U)).mapIso (tensorFibre g V T)).toLinearEquiv.injective
  exact (pull_tensor g V e.section₀ s).trans (moved_section e _).symm

theorem move_frame (e : LineFrame T U) (A : Frame V U ι)
    (B : Frame ((pullback g).obj V) (g ⁻¹ᵁ U) ι)
    (k : ∀ j, sectionMap g V U (A j) = B j) (j : ι) :
    sectionMap g (V ⊗ T) U ((A.map (tensorSections V e)) j) =
      (B.map (moveSections g V e)) j := by
  rw [A.map_apply,B.map_apply]
  exact (move_fibre e _).trans (congrArg (moveSections g V e) (k j))
end

section
/-! The same frame on the total family gives the upper test on both fibres. The change of the two binary bases on the special chart commutes with the twist. -/
def RelativeFrame.tensor (D : RelativeFrame g i V U m) (e : LineFrame T U) :
    RelativeFrame g i (V ⊗ T) U m where
  aff := D.aff
  gen := D.gen
  sp := D.sp
  frame := D.frame.map (tensorSections V e)
  generic := D.generic.map (moveSections g V e)
  closed := D.closed.map (moveSections i V e)
  lift_generic := move_frame e _ _ D.lift_generic
  lift_closed := move_frame e _ _ D.lift_closed

open EqualRay
variable {d n : ℕ} {t : EPI.Moment.Rotation.Model d n}
    {W : ModuleCat.{u} Γ(C,i ⁻¹ᵁ U)}

theorem RelativeFrame.marked_tensor (D : RelativeFrame g i V U t.r.n)
    (e : LineFrame T U) (P Q : Module.Basis Bool Γ(C,i ⁻¹ᵁ U) W)
    (x : Fin t.a → Γ(C,i ⁻¹ᵁ U)) :
    (tensorFibre i V T).hom.app (i ⁻¹ᵁ U) (markedFrame t (D.tensor e).closed P Q x) =
      tmulRight ((pullback i).obj V) (e.onPreimage i).section₀ (markedFrame t D.closed P Q x) :=
  moved_section e (markedFrame t D.closed P Q x)
end

section
/-! The additional line on the generic curve tensors the last factor in the binary presentation. The subline and both basis vectors are unchanged. -/
variable {H B : X.Modules} [H.IsQuasicoherent]
    (h : IsAffineOpen U) (b : Pair H U) (l : LineFrame B U)
    (η : V ≅ symPow H m ⊗ B)

theorem binaryFrame_app (j : Fin (m+1)) :
    η.hom.app U (binaryFrame h b l η j) =
      localForm h b l m (Pi.basisFun Γ(X,U) (Fin (m+1)) j) := by
  unfold binaryFrame
  dsimp only
  erw [Module.Basis.map_apply]
  exact ((sectionsFunctor U).mapIso η).toLinearEquiv.apply_symm_apply _

theorem localForm_tensor (e : LineFrame T U) (m : ℕ)
    (x : Fin (m+1) → Γ(X,U)) :
    (α_ (symPow H m) B T).hom.app U (tmulRight (symPow H m ⊗ B) e.section₀
      (localForm h b l m x)) = localForm h b (together l e) m x := by
  exact associator_hom_app_tmulRight (symPow H m) (L:=B) (G:=T) (U:=U)
    e.section₀ l.section₀ ((H.symmetricPowerSectionsIso h m).hom (write b m x))

theorem binaryFrame_test (A : Frame V U (Fin (m+1)))
    (k : ∀ j, η.hom.app U (A j) = localForm h b l m (Pi.basisFun Γ(X,U) (Fin (m+1)) j)) :
    A = binaryFrame h b l η := by
  apply DFunLike.ext
  intro j
  exact ((sectionsFunctor U).mapIso η).toLinearEquiv.injective
    ((k j).trans (binaryFrame_app h b l η j).symm)
end

section
/-! Every binary adapted frame on the lower generic test induces the prescribed binary frame after twisting once. -/
variable {H B : Y.Modules} [H.IsQuasicoherent]
    (η : (pullback g).obj V ≅ symPow H m ⊗ B)

def tensorPresentation (T : X.Modules) :
    (pullback g).obj (V ⊗ T) ≅ symPow H m ⊗ (B ⊗ (pullback g).obj T) :=
  tensorFibre g V T ≪≫ (η ▷ᵢ (pullback g).obj T) ≪≫ (α_ _ _ _)

theorem RelativeFrame.generic_tensor (D : RelativeFrame g i V U m)
    (d : Pair H (g ⁻¹ᵁ U)) (l : LineFrame B (g ⁻¹ᵁ U)) (e : LineFrame T U)
    (h : D.generic = binaryFrame D.gen d l η) :
    (D.tensor e).generic = binaryFrame D.gen d (together l (e.onPreimage g))
      (tensorPresentation η T) := by
  apply binaryFrame_test
  intro j
  change (α_ (symPow H m) B ((pullback g).obj T)).hom.app (g ⁻¹ᵁ U)
    ((η.hom ▷ (pullback g).obj T).app (g ⁻¹ᵁ U)
      ((tensorFibre g V T).hom.app (g ⁻¹ᵁ U) ((D.generic.map (moveSections g V e)) j))) = _
  rw [D.generic.map_apply]
  have u := moved_section (V:=V) (g:=g) e (D.generic j)
  erw [u]
  have k := whiskerRight_app_tmulRight ((pullback g).obj V) (L:=(pullback g).obj T)
    η.hom (U:=g ⁻¹ᵁ U) (e.onPreimage g).section₀ (D.generic j)
  erw [k]
  rw [h]
  erw [binaryFrame_app D.gen d l η j]
  exact localForm_tensor D.gen d l (e.onPreimage g) m _
end

end
end EPI.FastChain.LineCover
