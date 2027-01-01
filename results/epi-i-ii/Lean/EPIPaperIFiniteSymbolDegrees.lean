import EPIPaperICentralCurveAtlas

/-! Finite degree spaces inside the actual affine curve ring. No
finiteness assumption on that ring or on its flag ideals. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals


attribute [local instance 2100] Field.toCommRing
open MvPolynomial hiding X C
variable {d n j m : ℕ}

def degreeSpace (f : R K) (d n : ℕ) : Submodule K (Coord f) :=
  if n ≤ d then (restrictTotalDegree (Fin 2) K (d-n)).map (res f).toLinearMap else ⊥

instance finite_degreeSpace (f : R K) (d n : ℕ) :
    FiniteDimensional K (degreeSpace f d n) := by
  by_cases e : n ≤ d
  · rw [degreeSpace,ite_eq_left e]
    infer_instance
  · rw [degreeSpace,ite_eq_right e]
    infer_instance

theorem degree_read {A : Type u} [CommRing A] (σ : A →+* K) {g : Bin A} (h : FitsDegree d n g) (f : R K) :
    res f (MvPolynomial.map σ g) ∈ degreeSpace f d n := by
  rcases h with e|h
  · rw [e,map_zero,map_zero]
    exact Submodule.zero_mem _
  rw [degreeSpace,ite_eq_left (show n ≤ d by omega)]
  refine ⟨MvPolynomial.map σ g,(mem_restrictTotalDegree ..).mpr ?_,rfl⟩
  have l : (MvPolynomial.map σ g).totalDegree ≤ g.totalDegree := degree_change σ g
  omega

def boundedFamily (f : R K) (d l m : ℕ) : Submodule K (Fin (m+1) → Coord f) :=
  Submodule.pi Set.univ fun i => degreeSpace f d (i.val*l)

instance finite_boundedFamily (f : R K) (d l m : ℕ) :
    FiniteDimensional K (boundedFamily f d l m) := by
  let L : boundedFamily f d l m →ₗ[K] ((i : Fin (m+1)) → degreeSpace f d (i.val*l)) :=
    { toFun := fun v i => ⟨v.val i, v.property i (Set.mem_univ i)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective L
  intro v w e
  exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))

theorem bounded_read (hq : 0 < q) (hx : fibre K x ≠ 0)
    (dx : x.totalDegree ≤ (fibre K x).totalDegree)
    (dg : g.totalDegree ≤ d) (h : g ∈ initialWeightIdeal x (tau K) q w) :
    (planeChart hx).read hq h ∈ boundedFamily (fibre K x) d x.totalDegree (w/q) := by
  obtain ⟨u,l,e⟩ := bounded_coordinates PowerSeries.C PowerSeries.constantCoeff_C (parameter K) hx dx hq dg h
  intro i _
  change (planeChart hx).identify ((parameter K).coordinates hx w hq (classOf h) i) ∈ _
  rw [e]
  exact degree_read PowerSeries.constantCoeff (l i) _

end
end EPI.Incidence.Coble.TwoWeights
