import EPI.SeamCurveFieldProjective

/-! The strict sextic center in the simultaneous family is the projective line, over the original field. -/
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
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.Crossing
open EPI.Incidence.Coble.CenterMeet
attribute [local instance 2100] Field.toCommRing
theorem geometric [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        BlowBase.MarkedFamily e v W ∧ FiberEquation.Complete V W ∧
        Rational V ∧ (∀ (r : Resolution V) (Q : Quartics (Marked.point e)), Compatible V r Q) ∧
        IntegralFiber.IntegralPair v f s ∧ IsIntegral (FiberEquation.center V).subscheme ∧
        One v 67 f 6 s P ∧ Pair (μ:=μ) (Y:=T) v f s V W ∧ SmoothOfRelativeDimension 1 (centerMap V) ∧ IsProper (centerMap V) := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,a,m,u,i,k,d,r,t,j⟩ := IntegralFiber.geometric e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,a,m,u,center_rational u a,compatible u,i,k,d,r,t,j⟩

theorem complex :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        BlowBase.MarkedFamily (Marked.embed ℂ) v W ∧ FiberEquation.Complete V W ∧
        Rational V ∧ (∀ (r : Resolution V) (Q : Quartics (Marked.point (Marked.embed ℂ))), Compatible V r Q) ∧
        IntegralFiber.IntegralPair v f s ∧ IsIntegral (FiberEquation.center V).subscheme ∧
        One v 67 f 6 s P ∧ Pair (μ:=μ) (Y:=T) v f s V W ∧ SmoothOfRelativeDimension 1 (centerMap V) ∧ IsProper (centerMap V) := geometric _

end
end EPI.Incidence.Coble.CurveField
