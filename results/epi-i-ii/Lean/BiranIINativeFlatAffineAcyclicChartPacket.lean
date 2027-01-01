import BiranIINativeNoetherianAffineTildeAcyclic
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Literal native local witness and covering packet. -/
namespace BiranII.NativeFlatAffineAcyclicChartPacket
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

def Packet {T S : Scheme.{u}} (p : T ⟶ S) (V : S.affineOpens) : Prop :=
  ∃ (Z : Scheme.{u}) (q : Z ⟶ Spec Γ(S,V.val)) (j : Z ⟶ T),
    IsPullback q j V.property.fromSpec p ∧ IsIso q.appTop ∧
      ∀ n : ℕ, Subsingleton (Cohomology (SheafOfModules.unit Z.ringCatSheaf) (n+1))

def CoverPacket {T S : Scheme.{u}} {ι : Type w} (p : T ⟶ S) (C : ι → S.Opens) : Prop :=
  (⨆ i, C i) = ⊤ ∧ ∀ (i : ι) (V : S.affineOpens), V.val ≤ C i → Packet p V

end
end BiranII.NativeFlatAffineAcyclicChartPacket
