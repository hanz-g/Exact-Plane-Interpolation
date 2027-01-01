import EPINativeMovingGenericBoundaryAvoidance
import EPINativeScalarPrimePullback
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-! The generic member does not vanish at the actual reduced scalar
prime, and a member of the actual original complete basis generates
at the original prime. Both facts concern the same two native
prime points, with the generic member given by the exact rate
coefficients of the existing generic-boundary theorem. -/
namespace EPI.NativeMovingGenericPrimeNonvanishing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Scheme.IdealSheafData
open EPI.NativeMovingCartierPrimeAvoidance EPI.NativeMovingBasisBoundaryRestriction
open EPI.NativeMovingGenericBoundaryAvoidance EPI.NativeGenericRestrictionNonzero
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] IsNormalScheme.of_uniqueFactorizationMonoid_stalk

/-- An actual nonzero restriction to an integral subscheme generates
at its actual generic point. This uses nonvanishing on the native
pulled-back line, not a coordinate on that line. -/
theorem actual_native_nonzero_restriction_nonvanishing_generic
    {X Z : Scheme.{u}} [IsIntegral Z] (j : Z ⟶ X)
    (T : X.Modules) [SheafOfModules.isInvertible X T] (s : Γ(T,⊤))
    (hs : j.pullbackSectionsLE T ⊤ ⊤ j.preimage_top.ge s ≠ 0) :
    j (genericPoint Z) ∈ T.nonvanishingLocus s := by
  let Q : Z.Modules := (Scheme.Modules.pullback j).obj T
  let _ : SheafOfModules.isInvertible Z Q := inferInstanceAs
    (SheafOfModules.isInvertible Z ((Scheme.Modules.pullback j).obj T))
  let t : Γ(Q,⊤) := j.pullbackSectionsLE T ⊤ ⊤ j.preimage_top.ge s
  let U := Q.nonvanishingLocus t
  have hNE : Set.Nonempty (U : Set Z) := by
    by_contra h
    exact hs ((nonvanishingLocus_eq_bot_iff t).mp ((Opens.not_nonempty_iff_eq_bot U).mp h))
  obtain ⟨w,hw⟩ := hNE
  let _ : Nonempty U := ⟨⟨w,hw⟩⟩
  have hGen : genericPoint Z ∈ U := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U
  have hNat : U = j ⁻¹ᵁ T.nonvanishingLocus s :=
    j.nonvanishingLocus_pullbackSectionsLE_top (M := T) s
  rw [hNat] at hGen
  exact hGen

theorem actual_native_moving_generic_prime_nonvanishing
    {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    {X X' : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    [IsIntegral X'] [IsLocallyNoetherian X']
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ x : X', UniqueFactorizationMonoid (X'.presheaf.stalk x)]
    [X.Over (Spec (CommRingCat.of k))] [IsProper (X ↘ Spec (CommRingCat.of k))]
    [X'.Over (Spec (CommRingCat.of (FractionRing (MvPolynomial (Fin n) k))))]
    (g : X' ⟶ X)
    (H : IsPullback g (X' ↘ Spec (CommRingCat.of (FractionRing (MvPolynomial (Fin n) k))))
      (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k (FractionRing (MvPolynomial (Fin n) k))))))
    (D : SchemeWeilDivisor X)
    (hMove : ∀ y : CodimensionOnePoint X, ∃ a : Additive X.functionFieldˣ,
      0 ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor a ∧
      (D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor a) y = 0)
    (η : CodimensionOnePoint X) (ξ : CodimensionOnePoint X')
    (hξ : g (ξ : X') = (η : X))
    (b : Module.Basis (Fin (n+1)) k Γ((actualMovingLine D).obj,⊤)) :
    let T := (actualMovingLine D).obj
    let T' := (Scheme.Modules.pullback g).obj T
    let pb (t : Γ(T,⊤)) : Γ(T',⊤) := g.pullbackSections T ⊤ t
    let s : Γ(T',⊤) := pb (b 0) + ∑ i : Fin n, genericRate (k:=k) i • pb (b i.succ)
    ∃ j : Fin (n+1), (η : X) ∈ T.nonvanishingLocus (b j) ∧
      (ξ : X') ∈ T'.nonvanishingLocus s := by
  classical
  intro T T' pb s
  let _ : SheafOfModules.isInvertible X T := (actualMovingLine D).property
  let _ : SheafOfModules.isInvertible X' T' := inferInstanceAs
    (SheafOfModules.isInvertible X' ((Scheme.Modules.pullback g).obj T))
  let I : X.IdealSheafData := vanishingIdeal ⟨closure {(η : X)},isClosed_closure⟩
  let J := I.comap g
  let _ : IsIntegral I.subscheme := inferInstanceAs
    (IsIntegral (vanishingIdeal (X:=X) ⟨closure {(η : X)},isClosed_closure⟩).subscheme)
  have hηMem : (η : X) ∈ I.support := by
    change (η : X) ∈ ((vanishingIdeal (X:=X)
      ⟨closure {(η : X)},isClosed_closure⟩).support : Set X)
    rw [coe_support_vanishingIdeal]
    exact subset_closure rfl
  have hηGen : I.subschemeι (genericPoint I.subscheme) = (η : X) :=
    subschemeι_genericPoint_vanishingIdeal_closure_singleton (η : X)
  obtain ⟨j,hj⟩ : ∃ j : Fin (n+1),
      I.subschemeι.pullbackSectionsLE T ⊤ ⊤ I.subschemeι.preimage_top.ge (b j) ≠ 0 := by
    rcases actual_native_moving_basis_boundary_restriction k D hMove I η hηMem b with h₀ | ⟨i,hi⟩
    · exact ⟨0,h₀⟩
    · exact ⟨i.succ,hi⟩
  have hFrame := actual_native_nonzero_restriction_nonvanishing_generic I.subschemeι T (b j) hj
  have hFrameη : (η : X) ∈ T.nonvanishingLocus (b j) := by
    rw [← hηGen]
    exact hFrame
  obtain ⟨hInt,z,hzGen,_,_,_,_,_,hUnique⟩ :=
    NativeScalarPrimePullback.actual_native_scalar_prime_pullback
      (X ↘ Spec (CommRingCat.of k))
      (X' ↘ Spec (CommRingCat.of (FractionRing (MvPolynomial (Fin n) k)))) g H η
  let _ : IsIntegral J.subscheme := hInt
  have hξGen : (ξ : X') = J.subschemeι (genericPoint J.subscheme) :=
    (congrArg Subtype.val ((hUnique ξ).mp hξ)).trans hzGen
  have hNZ : J.subschemeι.pullbackSectionsLE T' ⊤ ⊤ J.subschemeι.preimage_top.ge s ≠ 0 :=
    actual_native_generic_moving_member_avoids_basechanged_boundary
      g H D hMove I η hηMem b
  have hGeneric := actual_native_nonzero_restriction_nonvanishing_generic J.subschemeι T' s hNZ
  refine ⟨j,hFrameη,?_⟩
  rw [hξGen]
  exact hGeneric

end
end EPI.NativeMovingGenericPrimeNonvanishing
