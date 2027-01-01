import EPIPaperICommonCoarseAllHorizontalOrders

/-! I, §7.5. Combine horizontal corrections with a given line, and transport signed orders to the ramified Laurent field. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}
open IsLocalRing EPI.Incidence.Coble.TwistedNode Specialization Plumbing Descent
variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))}
    {f : formalRing (X.presheaf.stalk x) →+* SpecialChart K}
    {p q : formalRing (X.presheaf.stalk x)} {m j : ℕ} {ξ : K}
    (s : Uniformization (localBase π x) f p q m) (h : IsPrimitiveRoot ξ m)
    {a b : ℤ}
attribute [local instance] weightModule

section
/-! I, §7.5. Insert an arbitrary ordinary line into the transition calculation. -/
open Overlap
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {i : Y ⟶ X} {T : Y.Opens} {I : ι → X.IdealSheafData} {d l : ι → ℤ}
    [IsLocallyNoetherian X] [IsClosedImmersion i]

/-- Keep the very same ordinary frame when inserting a prescribed
line bundle.  The premise for its order is tested only on the branch
we are reading, not on all possible embeddings into a Laurent field. -/
theorem with_correction (π : X ⟶ Spec (.of (PowerSeries K))) (d : ι → ℤ)
    (t : ∀ j, T ≤ i ⁻¹ᵁ (I j).support.compl)
    (L : InvertibleSheaf X) (v : OnFibre i L.obj T) :
    ∃ M : X.Modules, Twist I (LineBundleClass.mk L) d M ∧ ∃ a : OnFibre i M T,
    ∀ {x : X} {f : formalRing (X.presheaf.stalk x) →+* SpecialChart K}
      {p q : formalRing (X.presheaf.stalk x)} {m : ℕ} {ξ : K}
      (s : Uniformization (localBase π x) f p q m) (h : IsPrimitiveRoot ξ m)
      (w : ι → ℕ), (∀ j, w j < m) → (∀ j, Nonempty (Descent.AtNode s h (w j) (I j))) →
      ∃ r : Chart s h M (character w d),
        ∀ {U : X.Opens} (b : Branch i T U s) {z : ℤ},
          b.Order v (lineChart s h L) z → b.Order a r (z + amount m b.side w d) := by
  obtain ⟨N,g,u,k⟩ := corrected (π:=π) (d:=d) t
  have := g.finite
  have := isFinitePresentation_of_isInvertible L.obj
  refine ⟨_,by simpa only [mul_one,zero_add] using (Twist.line (I:=I) L).prod g,v.prod u,?_⟩
  intro x f p q m ξ s h w hw e
  obtain ⟨r,hr⟩ := k s h w hw e
  refine ⟨Descent.reindex s h (zero_add _) (productChart s h (lineChart s h L) r),?_⟩
  intro U b z o
  exact (o.prod (hr b)).reindex (zero_add _)
end

section
/-! I, §7.5. Ramify the two Laurent coordinates with the same exponent as the power cover. -/
open Pole
variable {v w : LaurentSeries K} {d e : ℤ}

/-- The same ramified parameter in both the ordinary Laurent field
and the completed representation. -/
def ramify (K : Type u) [Field K] (h : m ≠ 0) : LaurentSeries K →+* LaurentSeries K :=
  IsFractionRing.lift (g := (seriesIn K).comp (PowerSeries.expand m h).toRingHom)
    ((seriesIn_injective K).comp (expand_injective h))

theorem ramify_series (h : m ≠ 0) (p : PowerSeries K) :
    ramify K h (seriesIn K p) = seriesIn K (PowerSeries.expand m h p) :=
  IsFractionRing.lift_algebraMap (g := (seriesIn K).comp (PowerSeries.expand m h).toRingHom)
    ((seriesIn_injective K).comp (expand_injective h)) p

theorem ramify_X (K : Type u) [Field K] (h : m ≠ 0) :
    ramify K h (seriesIn K PowerSeries.X) = seriesIn K PowerSeries.X ^ m := by
  rw [ramify_series,PowerSeries.expand_X,map_pow]

theorem HasOrder.ramified (a : HasOrder v d) (h : m ≠ 0) :
    HasOrder (ramify K h v) (m*d) := by
  obtain ⟨u,rfl⟩ := a
  refine ⟨Units.map (PowerSeries.expand m h).toRingHom.toMonoidHom u,?_⟩
  rw [map_mul,ramify_series,map_zpow₀,ramify_X,zpow_mul,zpow_natCast]
  rfl
end

end
end EPI.FastChain.Coarse
