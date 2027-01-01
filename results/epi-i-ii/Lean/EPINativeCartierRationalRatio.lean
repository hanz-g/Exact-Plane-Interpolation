import EPINativeCartierRationalSectionBasis
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic

/-! The ratio of two actual global sections of the same Cartier line
on the nonvanishing locus of the first is exactly the ratio of their
native rational-section readbacks. This uses the literal inclusion
in the rational-function sheaf, not a chosen rational trivialization. -/
namespace EPI.NativeCartierRationalRatio
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open EPI.NativeCartierRationalSectionBasis
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  [X.Over (Spec (CommRingCat.of k))] [Nonempty (⊤ : X.Opens)]

/-- Read the native Cartier section after restriction through its
actual inclusion into rational functions. -/
theorem actual_native_cartier_rational_read_restriction
    (D : Scheme.CartierDivisor X) (U : X.Opens) [Nonempty U]
    (s : Γ(D.sheaf,⊤)) :
    nativeCartierRationalRead k D s =
      Scheme.rationalFunctionsEquiv U
        (Scheme.Modules.Hom.app D.sheafι U (D.sheaf.presheaf.map U.leTop.op s)) := by
  calc
    _ = Scheme.rationalFunctionsEquiv (⊤ : X.Opens)
        (Scheme.Modules.Hom.app D.sheafι ⊤ s) :=
      actual_native_cartier_rational_read_apply k D s
    _ = Scheme.rationalFunctionsEquiv U
        ((Scheme.rationalFunctions X).presheaf.map U.leTop.op
          (Scheme.Modules.Hom.app D.sheafι ⊤ s)) :=
      (Scheme.rationalFunctionsEquiv_map U.leTop _).symm
    _ = _ := congrArg (Scheme.rationalFunctionsEquiv U)
      (Scheme.Modules.Hom.naturality_apply D.sheafι U.leTop s).symm

/-- On the actual nonvanishing open of the selected native section
the actual section ratio multiplies the selected rational readback
to the other rational readback. The frame is the supplied section
itself. -/
theorem actual_native_cartier_rational_section_ratio
    {ι : Type u} (D : Scheme.CartierDivisor X) (s : ι → Γ(D.sheaf,⊤))
    (i j : ι) {x : X}
    (hx : x ∈ D.sheaf.nonvanishingLocus (s i)) :
    let U := D.sheaf.nonvanishingLocus (s i)
    let _ : Nonempty U := ⟨⟨x,hx⟩⟩
    nativeCartierRationalRead k D (s j) =
      X.germToFunctionField U (D.toInvertibleSheaf.sectionRatio s i j) *
        nativeCartierRationalRead k D (s i) := by
  intro U hU
  let _ : Nonempty U := hU
  let a : Γ(X,U) := D.toInvertibleSheaf.sectionRatio s i j
  let r (t : Γ(D.sheaf,⊤)) : Γ(D.sheaf,U) := D.sheaf.presheaf.map U.leTop.op t
  let F := Scheme.Modules.Hom.appₗ D.sheafι U
  let e := Scheme.rationalFunctionsEquiv U
  have hRel : a • r (s i) = r (s j) := D.toInvertibleSheaf.sectionRatio_smul s i j
  have hRead (t : Γ(D.sheaf,⊤)) : nativeCartierRationalRead k D t = e (F (r t)) :=
    actual_native_cartier_rational_read_restriction (k:=k) D U t
  change nativeCartierRationalRead k D (s j) =
    X.germToFunctionField U a * nativeCartierRationalRead k D (s i)
  calc
    _ = e (F (r (s j))) := hRead _
    _ = e (F (a • r (s i))) := congrArg (fun t : Γ(D.sheaf,U) => e (F t)) hRel.symm
    _ = e (a • F (r (s i))) := congrArg e (F.map_smul a (r (s i)))
    _ = X.germToFunctionField U a * e (F (r (s i))) := by
      rw [e.map_smul,Algebra.smul_def,RingHom.algebraMap_toAlgebra]
    _ = _ := congrArg (fun q : X.functionField => X.germToFunctionField U a * q) (hRead _).symm

end
end EPI.NativeCartierRationalRatio
