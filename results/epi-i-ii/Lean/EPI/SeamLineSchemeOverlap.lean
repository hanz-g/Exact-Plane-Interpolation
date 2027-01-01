import EPI.SeamLineSchemePiece

/-! Pullback of the actual center pieces represents agreement in plane and angular coordinates. -/
namespace EPI.Incidence.Coble.LineScheme
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPI.Incidence.Coble.ParameterOpen
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {i k : Fin 2}
variable {U W : ParameterOpen.Window e F} {Q Q' : NormalBase.Quartics (point e)}
open EPI.Incidence.Coble.MixedInverse

theorem compare [CharZero K] [IsAlgClosed K]
    (φ : Surface (U.piece Q i) →ₐ[K] A) (ψ : Surface (W.piece Q' k) →ₐ[K] A) :
    pull φ ≫ pieceMap U Q i = pull ψ ≫ pieceMap W Q' k ↔
    Agrees (pointOf e U.index (φ.comp (ParameterOpen.project _)))
      (pointOf e W.index (ψ.comp (ParameterOpen.project _))) := by
  rw [pieceMap,pieceMap,← Category.assoc,← Category.assoc,← pull_comp,← pull_comp,
      test,AlgHom.comp_apply,AlgHom.comp_apply,invCoord_X,invCoord_X,target_overlap φ ψ]

theorem meet [CharZero K] [IsAlgClosed K]
    (φ : Surface (U.piece Q i) →ₐ[K] A) (ψ : Surface (W.piece Q' k) →ₐ[K] A) :
    Agrees (pointOf e U.index (φ.comp (ParameterOpen.project _)))
      (pointOf e W.index (ψ.comp (ParameterOpen.project _))) ↔
    ∃! d : affine A ⟶ pullback (pieceMap U Q i) (pieceMap W Q' k),
      d ≫ pullback.fst _ _ = pull φ ∧ d ≫ pullback.snd _ _ = pull ψ := by
  rw [← compare φ ψ]
  constructor
  · intro h
    refine ⟨pullback.lift _ _ h,⟨pullback.lift_fst ..,pullback.lift_snd ..⟩,?_⟩
    intro d m
    apply pullback.hom_ext
    · rw [m.1,pullback.lift_fst]
    · rw [m.2,pullback.lift_snd]
  · rintro ⟨d,⟨h,l⟩,_⟩
    rw [← h,← l,Category.assoc,Category.assoc,pullback.condition]

end
end EPI.Incidence.Coble.LineScheme
