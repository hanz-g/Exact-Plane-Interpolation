import EPI.DirectionsHasse

/-! The original polynomial systems underlying the maxima. No jet-space
coordinates occur in their membership criterion. Here d denotes ordinary degree. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Cluster
variable {I J : Type*} [CharZero K]
  (u : J ⊕ I → K × K) (n : J → ℕ) (q : I → Cluster K) (d : ℕ)

variable (p : I → Orders)

def withOrders (o : Cluster K) (v : K × K) (w : Orders) (f : R K) : Prop :=
  f ∈ markedIdeal v ^ w.l ∧ ∀ j, w.l ≤ j → j < w.cutoff →
    w.divisor o (j-w.l) ∣ top j (shift v f)

theorem test_center (o : Cluster K) (v : K × K) (w : Orders) (x : Lower K d) :
    w.holds o (fun j => chartSymbol (frame K) affineEvaluation (Plane.sections K d) v j x) ↔
      withOrders o v w (polynomial K d x) := by
  unfold Orders.holds withOrders
  simp only [Taylor.leading]
  rw [← jet_iff_ideal]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h
    funext i
    exact (Taylor.hasse v x i).symm.trans (h i.val i.isLt)
  · intro h j hj
    exact (Taylor.hasse v x (⟨j,hj⟩ : Fin w.l)).trans (congrFun h _)

theorem test_iff (x : Lower K d) :
    x ∈ prescribed (planeC u n d) q (planeF u d) p ↔
    (∀ t, polynomial K d x ∈ markedIdeal (u (.inl t)) ^ n t) ∧
    ∀ i, withOrders (q i) (u (.inr i)) (p i) (polynomial K d x) := by
  rw [finite_iff,← mem_ker,planeC,singles,jets_eq,mem_ker,atSites_iff_ideal]
  exact and_congr Iff.rfl (forall_congr' fun i => test_center _ _ _ _ _)

def planeSystem : Submodule K (R K) :=
  (prescribed (planeC u n (d+1)) q (planeF u (d+1)) p).map (polynomial K (d+1))

theorem mem_planeSystem (f : R K) :
    f ∈ planeSystem u n q d p ↔ f.totalDegree ≤ d ∧
      (∀ t, f ∈ markedIdeal (u (.inl t)) ^ n t) ∧
        ∀ i, withOrders (q i) (u (.inr i)) (p i) f := by
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨polynomial_degree x,(test_iff ..).mp h⟩
  rintro ⟨e,h⟩
  have a : f ∈ range (polynomial K (d+1)) := by
    rw [polynomial_range,mem_restrictTotalDegree]
    exact e
  obtain ⟨x,rfl⟩ := a
  exact ⟨x,(test_iff ..).mpr h,rfl⟩

instance system_finite : Module.Finite K (planeSystem u n q d p) := by
  unfold planeSystem
  infer_instance

theorem planeSystem_rank :
    finrank K (planeSystem u n q d p) =
      finrank K (prescribed (planeC u n (d+1)) q (planeF u (d+1)) p) :=
  (Submodule.equivMapOfInjective _ (polynomial_injective K (d+1)) _).finrank_eq.symm

end Cluster

end
end EPI.Quartet
