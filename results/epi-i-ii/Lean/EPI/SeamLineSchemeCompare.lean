import EPI.SeamLineSchemeGluing

/-! The glued center is independent of the quartics via canonical comparisons respecting the actual coordinates. -/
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
open EPI.Incidence.Coble.Normal
variable {v₀ : Ten → Geometric K × Geometric K} {q f : Bridge.Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y f}
def comparison (b : Resolution V) (Q Q' : NormalBase.Quartics (point e)) :
    center b Q ≅ center b Q' := (normalization b Q).trans (normalization b Q').symm

theorem agrees_on_pieces [CharZero K] [IsAlgClosed K] (b : Resolution V) (j l : Label V)
    (φ : Surface (algebra Q j) →ₐ[K] A) (ψ : Surface (algebra Q' l) →ₐ[K] A) :
    pull φ ≫ includePiece b Q j ≫ (comparison b Q Q').hom = pull ψ ≫ includePiece b Q' l ↔
      MixedInverse.Agrees
        (MixedInverse.pointOf e j.2.val.index (φ.comp (ParameterOpen.project _)))
        (MixedInverse.pointOf e l.2.val.index (ψ.comp (ParameterOpen.project _))) := by
  rw [← cancel_mono (normalization b Q').hom,Category.assoc,Category.assoc,comparison,
    Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id,Category.comp_id,on_piece,
    Category.assoc,on_piece]
  exact compare (U:=j.2.val) (W:=l.2.val) (Q:=Q) (Q':=Q') (i:=j.1) (k:=l.1) φ ψ

theorem comparison_trans (b : Resolution V) (Q Q' Q'' : NormalBase.Quartics (point e)) :
    comparison b Q Q' ≪≫ comparison b Q' Q'' = comparison b Q Q'' := by
  ext1
  simp [comparison]

theorem center_integral (b : Resolution V) (Q : NormalBase.Quartics (point e)) :
    IsIntegral (center b Q) := by
  have := integral K
  exact AlgebraicGeometry.IsIntegral.of_isIso (normalization b Q).inv

end
end EPI.Incidence.Coble.LineScheme
