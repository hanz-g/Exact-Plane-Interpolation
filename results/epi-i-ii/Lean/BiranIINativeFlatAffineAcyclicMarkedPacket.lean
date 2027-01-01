import BiranIINativeFlatAffineAcyclicChartPacket
import BiranIINativeReesAffineRefinement
import BiranIINativeFlatChainedReesRangeClaims

/-! Actual native marked affine refinement. All ideal transport is
already expressed on the literal refined ideal via hClaims; this proof
only selects the real scalar chart arrow and checks its actual packet. -/
namespace BiranII.NativeFlatAffineAcyclicChartPacket
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeReesAffineRefinement BiranII.OriginalFirstMarkedFlatReesHZero
open BiranII.OriginalFirstMarkedFlatReesAcyclic BiranII.NativeFlatChainedReesRangeClaims
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_marked_affine_acyclic_packet
    {T S : Scheme.{u}} (p : T ⟶ S) (U V : S.affineOpens) (hV : V.val ≤ U.val)
    (J : Ideal Γ(S,U.val)) (m : Proj (grade J) ⟶ T)
    (H : IsPullback (Proj.toSpecCoeff (grade J)) m U.property.fromSpec p)
    (hClaims : ∀ (r : Γ(S,U.val) →+* Γ(S,V.val)), r.Flat →
      NativeMarkedRangeReesHZeroClaim Γ(S,V.val) (J.map r) ∧
        NativeMarkedRangeReesHigherZeroClaim Γ(S,V.val) (J.map r)) : Packet p V := by
  obtain ⟨r,hr,_hd,a,_HA,HB⟩ :=
    actual_native_rees_affine_refinement p U V hV J m H
  let R : CommRingCat.{u} := Γ(S,V.val)
  let K : Ideal R := J.map r.hom
  have h0 : NativeMarkedRangeReesHZeroClaim R K := (hClaims r.hom hr).1
  have hZ : NativeMarkedRangeReesHigherZeroClaim R K := (hClaims r.hom hr).2
  let Z : Scheme.{u} := Proj (grade K)
  let q : Z ⟶ Spec R := Proj.toSpecCoeff (R := R) (grade K)
  let j : Z ⟶ T := a ≫ m
  have hQ : IsPullback q j V.property.fromSpec p := HB
  have hq : IsIso q.appTop :=
    (ConcreteCategory.isIso_iff_bijective q.appTop).mpr h0
  have hz : ∀ n : ℕ, Subsingleton (Cohomology (SheafOfModules.unit Z.ringCatSheaf) (n+1)) := hZ
  exact ⟨Z,q,j,hQ,hq,hz⟩

end
end BiranII.NativeFlatAffineAcyclicChartPacket
