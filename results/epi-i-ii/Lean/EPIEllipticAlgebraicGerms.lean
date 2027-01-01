import EPIEllipticTorusKernel

/-! The scalar span of the original, unfiltered germs in any extension, e.g. an algebraic closure. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Normal
variable {K : Type*} [Field K]

open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)

open PowerSeries Module
variable {D : Coble.Div} {A : Powers} {z : ℚ}

variable {n o : ℕ} {l : ℕ → ℤ}
open scoped LaurentSeries
open EPI.Incidence.Coble.SmoothingWithArcs

open LinearMap
open scoped TensorProduct Classical
namespace Torus
variable (s : Torus K D)

variable [CharZero K] (L : Type*) [Field L] [Algebra (LaurentSeries K) L]
  (b : Balanced n (n-2*(numbers D).x) l) (p : 0 < n)

def germSpan (n : ℕ) : Submodule L (Rows L n) :=
  Submodule.span L (Set.range fun x : s.characters n => fun i : Fin (n+1) =>
    PowerSeries.map (algebraMap (LaurentSeries K) L) (coeff i (s.germ n x.val)))

theorem span_le : s.germSpan L n ≤ LinearMap.range (extendRows L (s.taylor b p)) := by
  apply Submodule.span_le.mpr
  rintro y ⟨x,rfl⟩
  refine ⟨(1:L) ⊗ₜ[LaurentSeries K] x,?_⟩
  funext i
  rw [extendRows_tmul,one_smul]
  rfl

def checked (A : Powers) (z : ℚ) (o : ℕ) :=
  LinearMap.ker (readJet (rows A.a z o) (extendRows L (s.taylor b p)))

theorem finite_checked (A : Powers) (z : ℚ) (o : ℕ) :
    FiniteDimensional L (s.checked L b p A z o) := by
  have := s.finite_characters b p
  unfold checked
  infer_instance

theorem checked_rank (A : Powers) (z : ℚ) (o : ℕ) :
    finrank L (s.checked L b p A z o) =
      finrank (LaurentSeries K) (s.space A z n o) := by
  rw [checked,rank_extend,(s.taylorKernel b p A z o).finrank_eq]

def observe (A : Powers) (z : ℚ) (o : ℕ) :
    s.checked L b p A z o →ₗ[L] Rows L n :=
  (extendRows L (s.taylor b p)).comp (s.checked L b p A z o).subtype

end Torus

end
end EPI.Elliptic
