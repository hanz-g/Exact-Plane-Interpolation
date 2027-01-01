import EPIPaperICommonCoarseTwistAndRamify
import EPIPaperICommonCoordinateFourEnds

/-! I, §7.5. Realize the transition field on the very same principal overlap used by the rank test. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. The scalar branch of the original curve agrees with specialization of the uniformizing chart. -/
open IsLocalRing EPI.Incidence.Coble.TwistedNode Specialization Plumbing Descent Pole
open FirstRank (CompletedNode)
variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))}
  {m d : ℕ} {y : Y} {i : Y ⟶ X} [IsClosedImmersion i] {F : Y.Modules}
  {v w : Spec (.of (PowerSeries K)) ⟶ Y}
  {p q : formalRing (X.presheaf.stalk (i y))} {t : Completion.PairedAt y v w}
  (s : Uniformization (localBase π (i y)) (specializeAt i t) p q m)
  {c : CompletedNode K F y d} (e : c.e = t.equiv)

include e in
theorem read_axis (hy : i y ∈ U) (a : Fin 2) (r : Γ(X,U)) :
    PowerSeries.expand m s.nz (c.coarse (N:=i ⁻¹ᵁ U) hy a (i.app U r)) =
      nodeBranch K a (specialize K (s.φ (atHat _ hy r))) := by
  rw [s.cut,nodeCover_branch]
  unfold FirstRank.CompletedNode.coarse FirstRank.CompletedNode.germs
  rw [e]
  simp only [RingHom.comp_apply]
  unfold specializeAt
  rw [nodeMap_of]
  erw [i.germ_stalkMap_apply]
  rfl
end

section
/-! I, §7.5. Realize a branch using the principal overlaps of the four actual arcs. -/
open IsLocalRing EPI.Incidence.Coble.TwistedNode Specialization Plumbing Descent Pole
open FirstRank (CompletedNode)
variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))}
  {m d : ℕ} {y : Y} {i : Y ⟶ X} [IsClosedImmersion i] {F : Y.Modules}
  {v w : Spec (.of (PowerSeries K)) ⟶ Y}
  {p q : formalRing (X.presheaf.stalk (i y))} {t : Completion.PairedAt y v w}
  (s : Uniformization (localBase π (i y)) (specializeAt i t) p q m)
  {c : CompletedNode K F y d} (e : c.e = t.equiv)
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
  {b : Y ⟶ Spec (.of K)} {D : FourPoint ρ o b}
  {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
  {a : Fin 2} {hy : i y ∈ U} (r : Coordinate.ChartOverlap A (c.coarse (N:=i ⁻¹ᵁ U) hy a) φ)

/-- Compare the actual punctured arc and both specializations in the
same field. The underlying principal overlap need not be changed. -/
def on_axis (e : c.e = t.equiv) (u : IsAffineOpen U)
    (r : Coordinate.ChartOverlap A (c.coarse (N:=i ⁻¹ᵁ U) hy a) φ) :
    Branch i D.O U s where
  point := hy
  side := a
  aff := u
  W := r.W
  near := leOfHom r.j
  far := leOfHom r.k
  principal := ⟨r.t,r.eq⟩
  γ := (ramify K s.nz).comp r.γ
  scalar z := by
    change ramify K s.nz (r.γ (baseMap r.k (i.app U z))) = _
    rw [r.local_read,ramify_series,read_axis s e]

theorem on_axis_base (e : c.e = t.equiv) (u : IsAffineOpen U)
    (z : Γ(Y,i ⁻¹ᵁ U)) :
    (on_axis s e u r).γ (baseMap r.k z) =
      seriesIn K (PowerSeries.expand m s.nz (c.coarse (N:=i ⁻¹ᵁ U) hy a z)) := by
  change ramify K s.nz (r.γ _) = _
  rw [r.local_read,ramify_series]
end

section
/-! I, §7.5. Read both restrictions in the same field, on the chart used in the rank test. -/
open IsLocalRing EPI.Incidence.Coble.TwistedNode Specialization Plumbing Descent Pole
open FirstRank (CompletedNode)
variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))}
  {m d : ℕ} {y : Y} {i : Y ⟶ X} [IsClosedImmersion i] {F : Y.Modules}
  {v w : Spec (.of (PowerSeries K)) ⟶ Y}
  {p q : formalRing (X.presheaf.stalk (i y))} {t : Completion.PairedAt y v w}
  (s : Uniformization (localBase π (i y)) (specializeAt i t) p q m)
  {c : CompletedNode K F y d} (e : c.e = t.equiv)
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
  {b : Y ⟶ Spec (.of K)} {D : FourPoint ρ o b}
  {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
  {a : Fin 2} {hy : i y ∈ U} (r : Coordinate.ChartOverlap A (c.coarse (N:=i ⁻¹ᵁ U) hy a) φ)

theorem on_axis_branch (e : c.e = t.equiv) (u : IsAffineOpen U)
    (m₀ : c.s.m = m) (z : Γ(Y,i ⁻¹ᵁ U)) :
    (on_axis s e u r).γ (baseMap r.k z) =
      seriesIn K (c.branch (N:=i ⁻¹ᵁ U) hy a z) := by
  rw [on_axis_base]
  subst m
  exact congrArg (seriesIn K) (c.branch_eq (N:=i ⁻¹ᵁ U) hy a z).symm

theorem on_axis_poly (e : c.e = t.equiv) (u : IsAffineOpen U) (g : Polynomial K) :
    (on_axis s e u r).γ (baseMap r.j (A.poly g)) = ramify K s.nz (φ g) := by
  change ramify K s.nz (r.γ _) = _
  rw [r.ordinary]
end

end
end EPI.FastChain.Coarse
