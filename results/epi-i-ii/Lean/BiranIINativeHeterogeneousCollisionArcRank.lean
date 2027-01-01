import BiranIINativeHeterogeneousCollisionParameterFiniteType
import BiranIIFixedTwistArcFamily

/-! The actual heterogeneous parameter ring of the flattened original
marked labels carries every coefficient of the moving Hasse matrix.
Use the existing regular_arc_pi and scalar proof on a bookkeeping
singleton only to combine scalar entries, then evaluate that
polynomial in the literal native parameter coproduct. The rank
certificate itself is in that native ring, not in a substitute
configuration scheme. -/
namespace BiranII.NativeHeterogeneousCollisionArcRank
open Module LinearMap NativeAffineMarkParameterRing
open NativeHeterogeneousCollisionParameterFiniteType
set_option autoImplicit false
noncomputable section
universe u v

variable {k : Type u} [Field k] [CharZero k] {V : Type v}
  [AddCommGroup V] [Module k V] {I : Type u} {C : I → Type u}
  (A : I → CommAlgCat.{u} k) (T : ∀ i, Frame k (A i))
  (c : ∀ i, V →ₗ[k] A i) (n : ∀ i, C i → ℕ)

def heterogeneousCollisionChartJets (q : ∀ z : Σ i,C i, A z.1 →ₐ[k] k) :
    V →ₗ[k] Targets k (allOrders n) :=
  LinearMap.pi fun z => LinearMap.pi fun j =>
    chartSymbol (T z.1) (_root_.id : (A z.1 →ₐ[k] k) → A z.1 →ₐ[k] k)
      (c z.1) (q z) j.val

def heterogeneousCollisionTaylor (q₀ : ∀ i, A i →ₐ[k] k) (i : I) (j : ℕ) :
    V →ₗ[k] Layer k j :=
  chartSymbol (T i) (_root_.id : (A i →ₐ[k] k) → A i →ₐ[k] k) (c i) (q₀ i) j

theorem actual_native_heterogeneous_collision_arc_rank_open
    [IsAlgClosed k] [Fintype I] [∀ i, Fintype (C i)] [FiniteDimensional k V]
    (hD : ∀ i, IsDomain (A i)) (hFt : ∀ i, Algebra.FiniteType k (A i))
    (q₀ : ∀ i, A i →ₐ[k] k) (p : ∀ i, C i → k × k)
    (L : Type u) [Field L] [Algebra (PowerSeries k) L] [IsFractionRing (PowerSeries k) L] :
    let B := fun z : Σ i, C i => A z.1
    ∃ δ : parameterRing B, δ ≠ 0 ∧
      ∀ q : ∀ z : Σ i,C i, A z.1 →ₐ[k] k, parameterPoint B q δ ≠ 0 →
        finrank k (ker (heterogeneousCollisionChartJets A T c n q)) ≤
          finrank L (ker (genericMap L (FixedTwist.moving n p
            (heterogeneousCollisionTaylor A T c q₀)))) := by
  classical
  intro B
  let R := parameterRing B
  let P := ∀ z : Σ i,C i, A z.1 →ₐ[k] k
  let W := Targets k (allOrders n)
  let ev (q : P) : R →ₐ[k] k := parameterPoint B q
  let D := heterogeneousCollisionChartJets A T c n
  let E := FixedTwist.moving n p (heterogeneousCollisionTaylor A T c q₀)
  let σ : R →ₐ[k] PowerSeries k := parameterPoint B
    (fun z => chartMove (T z.1) (q₀ z.1) (p z.1 z.2))
  let S : Unit → R →ₐ[k] PowerSeries k := fun _ => σ
  have hV (x : V) : vectorArc ev S (fun y : Unit → P => D (y ()) x)
      (fun d => E d x) := by
    apply regular_arc_pi
    intro z
    apply regular_arc_pi
    intro j
    apply regular_arc_pi
    intro l
    apply regular_arc_scalar
    let a := chartPartial (T z.1) l.val l.rev.val (c z.1 x)
    refine ⟨MvPolynomial.X ((),parameterInclusion B z a),?_ ,?_⟩
    · intro y
      rw [chart_eval_x]
      exact parameterPoint_inclusion B (y ()) z a
    · intro d
      rw [chart_arc_x]
      have hσ : S () (parameterInclusion B z a) =
          chartMove (T z.1) (q₀ z.1) (p z.1 z.2) a :=
        parameterPoint_inclusion B (fun z => chartMove (T z.1) (q₀ z.1) (p z.1 z.2)) z a
      rw [hσ]
      exact jet_taylor (T z.1) (p z.1 z.2) (q₀ z.1) d j.val (c z.1 x) l
  choose M hM hCoeff using fun i j => hV (finBasis k V j) ((finBasis k W).coord i)
  let F : CoordRing k R Unit →ₐ[k] R := MvPolynomial.aeval Prod.snd
  have hEval (q : P) (a : CoordRing k R Unit) :
      ev q (F a) = chartEval ev (fun _ : Unit => q) a := by
    have h : (ev q).comp F = MvPolynomial.aeval (fun z : Unit × R => ev q z.2) := by
      apply MvPolynomial.algHom_ext
      intro z
      simp [F]
    exact AlgHom.congr_fun h a
  have hArc (a : CoordRing k R Unit) :
      σ (F a) = chartArc k S a := by
    have h : σ.comp F = MvPolynomial.aeval (fun z : Unit × R => σ z.2) := by
      apply MvPolynomial.algHom_ext
      intro z
      simp [F]
    exact AlgHom.congr_fun h a
  let N : Fin (finrank k W) → Fin (finrank k V) → R := fun i j => F (M i j)
  let arc : R →+* L := (algebraMap (PowerSeries k) L).comp σ.toRingHom
  have hd (q : P) (i : Fin (finrank k W)) (j : Fin (finrank k V)) :
      ev q (N i j) = (finBasis k W).coord i (D q (finBasis k V j)) :=
    (hEval q (M i j)).trans (hM i j (fun _ => q))
  have he (i : Fin (finrank k W)) (j : Fin (finrank k V)) :
      arc (N i j) =
        algebraMap (PowerSeries k) L (rowSeries E (finBasis k V j) ((finBasis k W).coord i)) := by
    apply congrArg (algebraMap (PowerSeries k) L)
    ext d
    exact ((congrArg (PowerSeries.coeff d) (hArc (M i j))).trans
      (hCoeff i j d)).trans (row_coeff _ _ _ _).symm
  have hDense (a : R) (h : ∀ q : P, ev q a = 0) : arc a = 0 := by
    have hz : a = 0 := by
      by_contra hn
      obtain ⟨q,hq⟩ := actual_native_finite_parameter_rational_separation B
        (fun z => hD z.1) (fun z => hFt z.1) a hn
      exact hq (h q)
    rw [hz,map_zero]
  obtain ⟨δ,⟨q₁,h₁⟩,hOpen⟩ := arc_locus (fun q => (ev q).toRingHom) D L E N hd arc hDense he
    1 (by rw [map_one]; exact one_ne_zero)
  have hδ : δ ≠ 0 := fun h => h₁ (by rw [h,map_zero])
  exact ⟨δ,hδ,fun q hq => (hOpen q hq).2⟩

end
end BiranII.NativeHeterogeneousCollisionArcRank
