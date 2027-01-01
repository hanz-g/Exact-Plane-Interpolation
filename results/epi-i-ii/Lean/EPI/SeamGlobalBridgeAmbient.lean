import EPI.SeamGlobalBridgePoints

/-! The base of a tested bridge point is its actual marked surface point. -/
namespace EPI.Incidence.Coble.GlobalBridge
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.SplitSections EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.LocalDisk
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPI.Incidence.Coble.ParameterOpen
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {i k : Fin 2}
variable {U W : ParameterOpen.Window e F} {Q Q' : NormalBase.Quartics (point e)}
open EPI.Incidence.Coble.ProjectiveRows
open EPI.Incidence.Coble.Normal
variable {v₀ : Ten → Geometric K × Geometric K} {q f : Bridge.Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y f}
variable (r : Resolution V) (Q : NormalBase.Quartics (point e))
variable [CharZero K] [IsAlgClosed K] (s : Side)
variable (j : Index V) (φ : EquationRing Q s j →ₐ[K] A)
def under : Surface (j.1.2.val.piece Q j.1.1) →ₐ[K] A :=
  (φ.comp (restrictAlg Q s j)).comp (localize j.1.2.val Q j.1.1 j.2)

def ambient : MixedInverse.Ambient A :=
  MixedInverse.pointOf e j.1.2.val.index ((under Q s j φ).comp (ParameterOpen.project _))

theorem to_piece :
    (LineScheme.pull φ ≫ piece r Q s j) ≫ down r Q s ≫ (normalization r Q).hom =
    LineScheme.pull (under Q s j φ) ≫ pieceMap j.1.2.val Q j.1.1 := by
  rw [← Category.assoc,Category.assoc _ (piece r Q s j),down_test,Category.assoc]
  have t : lower r Q j ≫ (normalization r Q).hom =
      LineScheme.pull (localize j.1.2.val Q j.1.1 j.2) ≫ pieceMap j.1.2.val Q j.1.1 :=
    (Category.assoc _ (includePiece r Q j.1) (normalization r Q).hom).trans
      (congrArg (fun d => LineScheme.pull (localize j.1.2.val Q j.1.1 j.2) ≫ d)
        (on_piece r Q j.1))
  rw [t,under,pull_comp (localize j.1.2.val Q j.1.1 j.2),Category.assoc]

end
end EPI.Incidence.Coble.GlobalBridge
