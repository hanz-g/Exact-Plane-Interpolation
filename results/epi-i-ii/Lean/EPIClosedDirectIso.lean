import EPIClosedDirectBoundary

/-! The *specified* pullback-counit map is bijective for a closed
immersion. Dimension shifting uses the abstract cohomology comparison
only to detect acyclicity of one direct image at a time. -/

namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y : Scheme.{u}} (g : Y ⟶ X) [IsClosedImmersion g] (N : Y.Modules)

theorem direct_succ {S : ShortComplex Y.Modules} (h : S.ShortExact) (n : ℕ)
    (van : Subsingleton (Cohomology S.X₂ (n+1)))
    (e : Function.Surjective (direct g S.X₂ n))
    (q : Function.Bijective (direct g S.X₃ n)) :
    Function.Bijective (direct g S.X₁ (n+1)) := by
  have vx : Subsingleton (Cohomology ((pushforward g).obj S.X₂) (n+1)) := by
    let b := TauCeti.AlgebraicGeometry.cohomologyPushforwardIso g S.X₂ (n+1)
    exact (ConcreteCategory.bijective_of_isIso b.hom).1.subsingleton
  have k := push_exact g h
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro x hx
    obtain ⟨z,rfl⟩ := cohomologyδ_surjective k n (n+1) rfl vx x
    obtain ⟨u,hu⟩ := (exact_cohomologyMap_cohomologyδ h n (n+1) rfl _).mp
      ((direct_delta g h n z).symm.trans hx)
    obtain ⟨v,rfl⟩ := e u
    exact (exact_cohomologyMap_cohomologyδ k n (n+1) rfl _).mpr
      ⟨v,q.injective ((direct_natural g S.g n v).trans hu)⟩
  · intro x
    obtain ⟨y,hy⟩ := cohomologyδ_surjective h n (n+1) rfl van x
    obtain ⟨z,rfl⟩ := q.surjective y
    exact ⟨cohomologyδ k n (n+1) rfl z,(direct_delta g h n z).trans hy⟩

theorem direct_bijective (n : ℕ) : Function.Bijective (direct g N n) := by
  induction n generalizing N with
  | zero => exact direct_zero g N
  | succ n ih =>
    let D := quotientRow N
    have hi : Injective D.E := inferInstanceAs (Injective (Injective.under N))
    exact direct_succ g D.short n (inferInstanceAs (Subsingleton (Cohomology D.E (n+1))))
      (ih _).surjective (ih _)

def directIso (n : ℕ) : Cohomology ((pushforward g).obj N) n ≃+ Cohomology N n :=
  AddEquiv.ofBijective _ (direct_bijective g N n)

end
end EPI.ExtRow
