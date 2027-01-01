import EPI.SeamCurveFieldComparison

/-! The center of the next blow-up is a projective line over the prescribed residue field. -/
namespace EPI.Incidence.Coble.CurveField
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
variable {K : Type u} [Field K] {v : Ten → K × K} {a : Div}
variable {f : Bin K} {n : ℕ} {e : FieldOfDefinition →+* K} {F : H 3 K}
variable {v₀ : Ten → Geometric K × Geometric K} {q s : Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {P : Fin 2 → Geometric K}
variable [CharZero K] [IsAlgClosed K]

def Rational (V : Cover Y s) : Prop :=
  ∃ E : CommonOpen.Center V ≅ ProjCoordinates.space K 1,
    E.hom ≫ ProjCoordinates.ground K 1 = centerMap V

omit [CharZero K] [IsAlgClosed K] in
theorem rational {r : Resolution V} {Q : Quartics (Marked.point e)} (a : Compatible V r Q) :
    Rational V := by
  obtain ⟨j,t,_,_,_,_,E,⟨b,_⟩,_⟩ := a
  exact ⟨E ≪≫ ProperBridge.centerProj r Q,by
    rw [Iso.trans_hom,Category.assoc,ProperBridge.center_base,b]⟩

theorem center_rational (a : FiberEquation.Complete V W) (l : ProperBridge.Complete V) :
    Rational V := by
  obtain ⟨_,r,_⟩ := l
  exact rational (compatible a r (quartics e))

theorem center_line (a : FiberEquation.Complete V W) (r : Resolution V)
    (Q : Quartics (Marked.point e)) :
    ∃ E : CommonOpen.Center V ≅ LineScheme.line K,
      E.hom ≫ LineScheme.base K = centerMap V := by
  obtain ⟨j,t,_,_,_,_,E,⟨b,_⟩,_⟩ := compatible a r Q
  exact ⟨E ≪≫ LineScheme.normalization r Q,by rw [Iso.trans_hom,Category.assoc];exact b⟩

end
end EPI.Incidence.Coble.CurveField
