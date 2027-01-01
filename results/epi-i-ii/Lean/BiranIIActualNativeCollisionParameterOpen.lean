import BiranIIArcs
import BiranIINativeOriginalRosterConfigurationOpen

/-! The polynomial principal certificate of the original all-degree
collision calculation is evaluated inside the actual affine parameter
coproduct of the very same chart. It therefore cuts out a dense open
of the original ordered configuration scheme, and the original chart
points are read back literally on that open. -/
namespace BiranII.NativeOriginalCollisionParameterOpen
open AlgebraicGeometry CategoryTheory
open NativeAffineMarkParameterRing NativeOriginalRosterConfigurationOpen
open NativeOrderedSchemePower NativeOrderedDistinctConfiguration
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativeCollisionPolynomialToParameter
    (k A : Type u) [Field k] [CommRing A] [Algebra k A] (I : Type u) :
    CoordRing k A I →ₐ[k] parameterRing (fun _ : I => CommAlgCat.of k A) :=
  MvPolynomial.aeval (fun z : I × A =>
    parameterInclusion (fun _ : I => CommAlgCat.of k A) z.1 z.2)

theorem actual_native_collision_parameter_eval
    (k A : Type u) [Field k] [CommRing A] [Algebra k A] {I : Type u}
    (q : I → A →ₐ[k] k) (f : CoordRing k A I) :
    parameterPoint (fun _ : I => CommAlgCat.of k A) q
        (nativeCollisionPolynomialToParameter k A I f) =
      chartEval (_root_.id : (A →ₐ[k] k) → A →ₐ[k] k) q f := by
  let B : I → CommAlgCat.{u} k := fun _ => CommAlgCat.of k A
  let F := nativeCollisionPolynomialToParameter k A I
  let E : CoordRing k A I →ₐ[k] k := MvPolynomial.aeval (fun z : I × A => q z.1 z.2)
  have h : (parameterPoint B q).comp F = E := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,a⟩
    have hF : F (MvPolynomial.X (i,a)) = parameterInclusion B i a :=
      MvPolynomial.aeval_X _ _
    have hE : E (MvPolynomial.X (i,a)) = q i a := MvPolynomial.aeval_X _ _
    exact (congrArg (parameterPoint B q) hF).trans
      ((parameterPoint_inclusion B q i a).trans hE.symm)
  exact AlgHom.congr_fun h f

theorem actual_native_collision_principal_on_original_roster
    {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [IsDomain A] [Algebra.FiniteType k A]
    {Y : Scheme.{u}} [IrreducibleSpace Y]
    (π : Y ⟶ Spec (CommRingCat.of k)) [Flat π] [LocallyOfFinitePresentation π]
    [IsSeparated π]
    (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
    (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    {I : Type u} [Fintype I] (test : (I → A →ₐ[k] k) → Prop)
    (hTest : principalOn (chartEval (_root_.id : (A →ₐ[k] k) → A →ₐ[k] k)) test) :
    let n := Fintype.card I
    ∃ G : (orderedPower π n).Opens,
      Dense (G : Set (orderedPower π n)) ∧
      Dense ((orderedDistinctOpen π n).ι ⁻¹' (G : Set (orderedPower π n))) ∧
      ∀ (t : Spec (CommRingCat.of k) ⟶ orderedPower π n)
        (_ht : t ≫ orderedGround π n = Spec.map (CommRingCat.ofHom (algebraMap k k)))
        (x : Spec (CommRingCat.of k)), t x ∈ G →
        ∃ q : I → A →ₐ[k] k, test q ∧
          ∀ i, t ≫ orderedProjection π n (Fintype.equivFin I i) =
            Spec.map (CommRingCat.ofHom (q i).toRingHom) ≫ v := by
  classical
  intro n
  obtain ⟨f,⟨q₀,h₀⟩,hOpen⟩ := hTest
  let B : I → CommAlgCat.{u} k := fun _ => CommAlgCat.of k A
  let δ : parameterRing B := nativeCollisionPolynomialToParameter k A I f
  have hδ : δ ≠ 0 := by
    intro hz
    exact h₀ ((actual_native_collision_parameter_eval k A q₀ f).symm.trans
      ((congrArg (parameterPoint B q₀) hz).trans (map_zero _)))
  let _ : ∀ i : I, IsOpenImmersion ((fun _ : I => v) i) := fun _ => inferInstanceAs (IsOpenImmersion v)
  obtain ⟨G,hDense,hDistinct,hRead⟩ :=
    actual_original_roster_dense_rank_open π B (fun _ : I => v) (fun _ => hv)
      (fun _ => inferInstanceAs (IsDomain A)) (fun _ => inferInstanceAs (Algebra.FiniteType k A)) δ hδ
  refine ⟨G,hDense,hDistinct,?_⟩
  intro t ht x hG
  obtain ⟨q,hq,hProj⟩ := (hRead k t ht x).mp hG
  have hValue : chartEval (_root_.id : (A →ₐ[k] k) → A →ₐ[k] k) q f ≠ 0 :=
    fun hz => hq ((actual_native_collision_parameter_eval k A q f).trans hz)
  exact ⟨q,hOpen q hValue,hProj⟩

end
end BiranII.NativeOriginalCollisionParameterOpen
