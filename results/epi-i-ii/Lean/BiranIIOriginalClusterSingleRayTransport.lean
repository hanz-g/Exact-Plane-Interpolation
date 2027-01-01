import BiranIIOriginalClusterNearStrictRows
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import BiranIINativeOriginalMovingDirectionWeightedPrincipalFrame

/-! Actual quartet transport: a determinant-scaled invertible linear
map of all four original points fixes two projective tangent rays,
moves the third and preserves General, Diagram and pace. Read back
the unchanged two actual native marks on the same chosen chart. -/
namespace BiranII.OriginalClusterSingleRayTransport
open AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Quartet EPI.Quartet.Cluster EPI.PlaneLine
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionDistinctNearRoster
open BiranII.OriginalClusterNearStrictRows
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k]

def rayDet (x y : k × k) : k := x.1*y.2-x.2*y.1

def rayScale (c : k) (x : k × k) : k × k := (c*x.1,c*x.2)

/-- Determinant-scaled linear map, no division or new affine choice:
it preserves the lines of u,v and carries w to the line of z. -/
def singleRayMap (u v w z x : k × k) : k × k :=
  let A := rayDet z v * rayDet u w
  let B := rayDet u z * rayDet w v
  (A*rayDet x v*u.1 + B*rayDet u x*v.1,
   A*rayDet x v*u.2 + B*rayDet u x*v.2)

private theorem singleRayMap_sub (u v w z x y : k × k) :
    singleRayMap u v w z (x-y) = singleRayMap u v w z x - singleRayMap u v w z y := by
  apply Prod.ext <;> simp only [singleRayMap,rayDet,Prod.fst_sub,Prod.snd_sub] <;> ring

private theorem singleRayMap_fixed_u (u v w z : k × k) :
    singleRayMap u v w z u =
      rayScale (rayDet z v * rayDet u w * rayDet u v) u := by
  apply Prod.ext <;> simp only [singleRayMap,rayDet,rayScale] <;> ring

private theorem singleRayMap_fixed_v (u v w z : k × k) :
    singleRayMap u v w z v =
      rayScale (rayDet u z * rayDet w v * rayDet u v) v := by
  apply Prod.ext <;> simp only [singleRayMap,rayDet,rayScale] <;> ring

private theorem singleRayMap_move_w (u v w z : k × k) :
    singleRayMap u v w z w = rayScale (rayDet w v * rayDet u w * rayDet u v) z := by
  apply Prod.ext <;> simp only [singleRayMap,rayDet,rayScale] <;> ring

private def rayLinear (u v : k × k) (A B : k) (x : k × k) : k × k :=
  (A*rayDet x v*u.1 + B*rayDet u x*v.1,
   A*rayDet x v*u.2 + B*rayDet u x*v.2)

private theorem rayLinear_area (u v x y r : k × k) (A B : k) :
    area (rayLinear u v A B x) (rayLinear u v A B y) (rayLinear u v A B r) =
      (A*B*(rayDet u v)^2)*area x y r := by
  simp only [area,rayLinear,rayDet]
  ring

private theorem singleRayMap_area (u v w z x y r : k × k) :
    area (singleRayMap u v w z x) (singleRayMap u v w z y) (singleRayMap u v w z r) =
      (rayDet z v * rayDet u w * (rayDet u z * rayDet w v) * (rayDet u v)^2) * area x y r :=
  rayLinear_area u v x y r (rayDet z v * rayDet u w) (rayDet u z * rayDet w v)

private theorem rayLinear_det (u v x y : k × k) (A B : k) :
    rayDet (rayLinear u v A B x) (rayLinear u v A B y) =
      (A*B*(rayDet u v)^2)*rayDet x y := by
  simp only [rayLinear,rayDet]
  ring

private theorem singleRayMap_det (u v w z x y : k × k) :
    rayDet (singleRayMap u v w z x) (singleRayMap u v w z y) =
      (rayDet z v * rayDet u w * (rayDet u z * rayDet w v) * (rayDet u v)^2) * rayDet x y :=
  rayLinear_det u v x y (rayDet z v * rayDet u w) (rayDet u z * rayDet w v)

private def rayLinearHom (u v : k × k) (A B : k) : (k × k) →ₗ[k] (k × k) where
  toFun := rayLinear u v A B
  map_add' x y := by
    apply Prod.ext <;> simp only [rayLinear,rayDet,Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' c x := by
    apply Prod.ext <;> simp only [rayLinear,rayDet,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply] <;> ring

/-- The determinant-scaled map really lies in GL₂(k). -/
theorem actual_single_ray_map_GL2 (u v w z : k × k)
    (hδ : rayDet z v * rayDet u w * (rayDet u z * rayDet w v) * (rayDet u v)^2 ≠ 0) :
    ∃ T : (k × k) ≃ₗ[k] (k × k), ∀ x, T x = singleRayMap u v w z x := by
  let F := rayLinearHom u v (rayDet z v * rayDet u w) (rayDet u z * rayDet w v)
  have hF (x : k × k) : F x = singleRayMap u v w z x := rfl
  have hInj : Function.Injective F := by
    intro x y h
    have h0 : singleRayMap u v w z (x-y) = (0 : k × k) := by
      rw [← hF, map_sub,h,sub_self]
    have hZ (b : k × k) : rayDet (x-y) b = 0 := by
      have hD := singleRayMap_det u v w z (x-y) b
      rw [h0] at hD
      have hEq : (rayDet z v * rayDet u w * (rayDet u z * rayDet w v) * (rayDet u v)^2) *
          rayDet (x-y) b = 0 := hD.symm.trans (by simp [rayDet])
      exact (mul_eq_zero.mp hEq).resolve_left hδ
    apply sub_eq_zero.mp
    exact Prod.ext (by simpa [rayDet] using hZ (0,1))
      (by
        have hyx : y.2-x.2 = 0 := by simpa [rayDet] using hZ (1,0)
        exact sub_eq_zero.mpr (sub_eq_zero.mp hyx).symm)
  exact ⟨LinearEquiv.ofInjectiveEndo F hInj,fun x => hF x⟩

private def moveCluster (o : Cluster k) (u v w z : k × k)
    (hδ : rayDet z v * rayDet u w * (rayDet u z * rayDet w v) * (rayDet u v)^2 ≠ 0) :
    Cluster k where
  v := o.v
  a := singleRayMap u v w z o.a
  b := singleRayMap u v w z o.b
  c := singleRayMap u v w z o.c
  d := singleRayMap u v w z o.d
  general := by
    constructor
    · rw [singleRayMap_area]; exact mul_ne_zero hδ o.general.abc
    · rw [singleRayMap_area]; exact mul_ne_zero hδ o.general.abd
    · rw [singleRayMap_area]; exact mul_ne_zero hδ o.general.cda
    · rw [singleRayMap_area]; exact mul_ne_zero hδ o.general.cdb
  pace := o.pace

private theorem moveCluster_roster (o : Cluster k) (u v w z : k × k)
    (hδ : rayDet z v * rayDet u w * (rayDet u z * rayDet w v) * (rayDet u v)^2 ≠ 0)
    (i : Fin 3) :
    originalClusterRayRoster (moveCluster o u v w z hδ) i =
      singleRayMap u v w z (originalClusterRayRoster o i) := by
  fin_cases i
  · exact (singleRayMap_sub u v w z o.b o.a).symm
  · exact (singleRayMap_sub u v w z o.c o.a).symm
  · change (if o.v.core.star then singleRayMap u v w z o.d - singleRayMap u v w z o.a
        else singleRayMap u v w z o.c - singleRayMap u v w z o.b) =
      singleRayMap u v w z (if o.v.core.star then o.d-o.a else o.c-o.b)
    by_cases h : o.v.core.star = true
    · simp only [h,ite_true]
      exact (singleRayMap_sub u v w z o.d o.a).symm
    · simp only [h]
      exact (singleRayMap_sub u v w z o.c o.b).symm

/-- Changing one actual quartet ray, while the two complementary ordered rays
remain the identical projective directions; the diagram and pace are unchanged. -/
theorem actual_original_cluster_move_one_ray
    (o : Cluster k) (r : Fin 3) (z : k × k)
    (hU : rayDet (originalClusterRayRoster o (r+1)) z ≠ 0)
    (hV : rayDet z (originalClusterRayRoster o (r+2)) ≠ 0) :
    ∃ (T : (k × k) ≃ₗ[k] (k × k)) (o' : Cluster k),
      o'.a = T o.a ∧ o'.b = T o.b ∧ o'.c = T o.c ∧ o'.d = T o.d ∧
      o'.v = o.v ∧ o'.pace = o.pace ∧
      (∃ c : k, c ≠ 0 ∧ originalClusterRayRoster o' r = rayScale c z) ∧
      ∀ i : Fin 3, i ≠ r → ∃ c : k, c ≠ 0 ∧
        originalClusterRayRoster o' i = rayScale c (originalClusterRayRoster o i) := by
  let u := originalClusterRayRoster o (r+1)
  let v := originalClusterRayRoster o (r+2)
  let w := originalClusterRayRoster o r
  have hUV : rayDet u v ≠ 0 :=
    actual_original_cluster_ray_roster_nonparallel o _ _ (by fin_cases r <;> decide)
  have hUW : rayDet u w ≠ 0 :=
    actual_original_cluster_ray_roster_nonparallel o _ _ (by fin_cases r <;> decide)
  have hWV : rayDet w v ≠ 0 :=
    actual_original_cluster_ray_roster_nonparallel o _ _ (by fin_cases r <;> decide)
  have hδ : rayDet z v * rayDet u w * (rayDet u z * rayDet w v) * (rayDet u v)^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hV hUW) (mul_ne_zero hU hWV)) (pow_ne_zero _ hUV)
  obtain ⟨T,hT⟩ := actual_single_ray_map_GL2 u v w z hδ
  let o' := moveCluster o u v w z hδ
  refine ⟨T,o',(hT o.a).symm,(hT o.b).symm,(hT o.c).symm,(hT o.d).symm,rfl,rfl,⟨rayDet w v * rayDet u w * rayDet u v,
    mul_ne_zero (mul_ne_zero hWV hUW) hUV,?_⟩,?_⟩
  · exact (moveCluster_roster o u v w z hδ r).trans (singleRayMap_move_w u v w z)
  intro i hi
  have hCases : ∀ r i : Fin 3, i ≠ r → i = r+1 ∨ i = r+2 := by decide
  have hi' := hCases r i hi
  rcases hi' with h | h
  · subst i
    exact ⟨rayDet z v * rayDet u w * rayDet u v,
      mul_ne_zero (mul_ne_zero hV hUW) hUV,
      (moveCluster_roster o u v w z hδ (r+1)).trans (singleRayMap_fixed_u u v w z)⟩
  · subst i
    exact ⟨rayDet u z * rayDet w v * rayDet u v,
      mul_ne_zero (mul_ne_zero hU hWV) hUV,
      (moveCluster_roster o u v w z hδ (r+2)).trans (singleRayMap_fixed_v u v w z)⟩

theorem actual_original_near_ray_scale_pivot_slope (d : k × k) (c : k) (hc : c ≠ 0) :
    originalNearPivot (rayScale c d) = originalNearPivot d ∧
      originalNearSlope (rayScale c d) = originalNearSlope d := by
  classical
  by_cases hd : d.1 = 0
  · simp [originalNearPivot,originalNearSlope,rayScale,hd]
  · refine ⟨?_,?_⟩
    · simp [originalNearPivot,rayScale,hc,hd]
    · simp only [originalNearSlope,rayScale,mul_eq_zero,hc,hd,false_or,ite_false]
      exact mul_div_mul_left _ _ hc

variable {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_near_ray_scale_same_mark
    (p : ι → k × k) (j : ι) (s : R k)
    (a : Fin 2 → BiranII.actualReesIndex (center p))
    (e : ∀ i : Fin 2, Cut (center p) (a i) s ≃+* NativeSelectedCutRing (p j) i s)
    (hKeep : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    (d : k × k) (c : k) (hc : c ≠ 0) :
    originalSelectedNearRayMark p j s a e hKeep (rayScale c d) =
      originalSelectedNearRayMark p j s a e hKeep d := by
  obtain ⟨hPivot,hSlope⟩ := actual_original_near_ray_scale_pivot_slope d c hc
  let F : Fin 2 → k → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup) :=
    fun i t => originalGlobalSelectedDirectionMark p j i s (a i) (e i) hKeep t
  change F (originalNearPivot (rayScale c d)) (originalNearSlope (rayScale c d)) =
    F (originalNearPivot d) (originalNearSlope d)
  exact congrArg₂ F hPivot hSlope

theorem actual_original_cluster_move_one_ray_same_marks
    (p : ι → k × k) (j : ι) (s : R k)
    (a : Fin 2 → BiranII.actualReesIndex (center p))
    (e : ∀ i : Fin 2, Cut (center p) (a i) s ≃+* NativeSelectedCutRing (p j) i s)
    (hKeep : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    (o : Cluster k) (r : Fin 3) (z : k × k)
    (hU : rayDet (originalClusterRayRoster o (r+1)) z ≠ 0)
    (hV : rayDet z (originalClusterRayRoster o (r+2)) ≠ 0) :
    let m (d : k × k) := originalSelectedNearRayMark p j s a e hKeep d
    ∃ o' : Cluster k, o'.v = o.v ∧ o'.pace = o.pace ∧
      m (originalClusterRayRoster o' r) = m z ∧
      ∀ i : Fin 3, i ≠ r → m (originalClusterRayRoster o' i) = m (originalClusterRayRoster o i) := by
  intro m
  obtain ⟨_T,o',_ha,_hb,_hc,_hd,hv,hP,⟨c,hc,hR⟩,hFixed⟩ := actual_original_cluster_move_one_ray o r z hU hV
  refine ⟨o',hv,hP,?_,?_⟩
  · exact (congrArg m hR).trans (actual_original_near_ray_scale_same_mark p j s a e hKeep z c hc)
  · intro i hi
    obtain ⟨c',hc',hR'⟩ := hFixed i hi
    exact (congrArg m hR').trans
      (actual_original_near_ray_scale_same_mark p j s a e hKeep (originalClusterRayRoster o i) c' hc')

theorem actual_original_cluster_move_one_finite_slope_same_marks
    (p : ι → k × k) (j : ι) (s : R k)
    (a : Fin 2 → BiranII.actualReesIndex (center p))
    (e : ∀ i : Fin 2, Cut (center p) (a i) s ≃+* NativeSelectedCutRing (p j) i s)
    (hKeep : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    (o : Cluster k) (r : Fin 3) (t : k)
    (hU : rayDet (originalClusterRayRoster o (r+1)) (1,t) ≠ 0)
    (hV : rayDet (1,t) (originalClusterRayRoster o (r+2)) ≠ 0) :
    let m (d : k × k) := originalSelectedNearRayMark p j s a e hKeep d
    ∃ o' : Cluster k, o'.v = o.v ∧ o'.pace = o.pace ∧
      m (originalClusterRayRoster o' r) =
        originalGlobalSelectedDirectionMark p j 0 s (a 0) (e 0) hKeep t ∧
      ∀ i : Fin 3, i ≠ r → m (originalClusterRayRoster o' i) = m (originalClusterRayRoster o i) := by
  intro m
  obtain ⟨o',hv,hP,hR,hFixed⟩ := actual_original_cluster_move_one_ray_same_marks
    p j s a e hKeep o r (1,t) hU hV
  let F : Fin 2 → k → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup) :=
    fun i x => originalGlobalSelectedDirectionMark p j i s (a i) (e i) hKeep x
  have hp : originalNearPivot (1,t) = 0 := by simp [originalNearPivot]
  have ht : originalNearSlope (1,t) = t := by simp [originalNearSlope]
  have hAt : m (1,t) = F 0 t := by
    change F (originalNearPivot (1,t)) (originalNearSlope (1,t)) = F 0 t
    exact congrArg₂ F hp ht
  exact ⟨o',hv,hP,hR.trans hAt,hFixed⟩

end
end BiranII.OriginalClusterSingleRayTransport
