import EPIDirectionConormal
import EPILiftedLineFamily

/-! Tangent linearity of the conormal class for every realized central divisor.
The same parameter equations work for all divisors. -/
namespace EPI.ActualNormalConnecting.Realized
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow EPI.ExtRow.Thickening BiranII.NativeClosedLineDiagram
open LineExtension
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w
variable {k : Type u} [Field k] {X Z : Scheme.{u}} [Z.Over (Spec (CommRingCat.of k))]
  {V : Type v} [AddCommGroup V] [Module k V] {ι : Type w}
  {i : Z ⟶ X} {s : ι → Γ(X,⊤)} (t : ι → V →ₗ[k] k)
  (gen : i.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range s)))
  (d : V → Direction i) (eval : ∀ v, (d v).Evaluates s t v)
  {L : Z.Modules} (P : LiftedLine d L) (C : Realized k L)

abbrev familyClass (v : V) : C.group :=
  C.velocityClass (d v).j (d v).T (P.N v) (P.onSlice v)

def extendsIn (v : V) : Prop :=
  ∃ r : Γ((P.N v).obj,⊤), (d v).j.pullbackSections (P.N v).obj ⊤ r =
    ((pullback (d v).j).obj (P.N v).obj).unitHomEquivTop
      (C.equationArrow ≫ (P.onSlice v).hom)

include gen eval in
theorem family_linear [IsClosedImmersion i] :
    let _ := overClosed k C.ideal
    ∃ l : V →ₗ[k] C.group, ∀ v, l v = familyClass d P C v := by
  let _ := overClosed k C.ideal
  obtain ⟨l,hl⟩ := P.linear t gen eval C.equationArrow
  exact ⟨C.readActual.toLinearMap.comp l,fun v => congrArg C.readActual (hl v)⟩

variable [∀ v, IsClosedImmersion (d v).j]
omit [AddCommGroup V] [Module k V]

theorem family_zero (v : V) : familyClass d P C v = 0 ↔ extendsIn d P C v :=
  C.velocity_zero (d v).j (d v).T (P.N v) (P.onSlice v) (d v).hp

theorem family_row [IsIntegral Z] (v : V) :
    ∃ (a : unitLine C.ideal.subscheme ⟶ C.inFamily (d v).j)
      (b : C.inFamily (d v).j ⟶ conormal C.ideal) (z : a ≫ b = 0)
      (r : (ShortComplex.mk a b z).ShortExact),
      familyClass d P C v = C.cls ⟨_,a,b,z,r⟩ ∧
      (∀ R : C.rows, (∃! u, (show C.rows from ⟨_,a,b,z,r⟩).Fixed R u) ↔
        familyClass d P C v = C.cls R) ∧
      ((∃! l : conormal C.ideal ⟶ C.inFamily (d v).j, l ≫ b = 𝟙 _) ↔ extendsIn d P C v) := by
  obtain ⟨a,b,z,r,h⟩ := C.velocity_row (d v).j (d v).T (P.N v) (P.onSlice v) (d v).hp
  let S : C.rows := ⟨_,a,b,z,r⟩
  refine ⟨a,b,z,r,h,fun R => ?_,?_⟩
  · exact (classify_rigid C.cartier C.rigid S R).trans (congrArg (· = C.cls R) h.symm).to_iff
  · exact (unique_lift C.cartier C.rigid S).trans
      ((congrArg (· = 0) h.symm).to_iff.trans (family_zero d P C v))

end
end EPI.ActualNormalConnecting.Realized
