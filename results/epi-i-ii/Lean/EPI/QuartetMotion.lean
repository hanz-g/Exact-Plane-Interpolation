import EPI.QuartetMatching

/-! Vary the affine realization of each diagram, fixing its actual
graded spaces. All normalized rows are transported to the same target,
and the special matrix itself is fixed. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap
namespace Cluster

structure Motion (q : Cluster K) where
  a : K × K
  b : K × K
  c : K × K
  d : K × K
  general : General a b c d
  fixed : ∀ k, q.v.target a b c d k = q.allowed k

namespace Motion
variable {q : Cluster K} (r : Motion q)
  {V : Type*} [AddCommGroup V] [Module K V] (F : ∀ j, V →ₗ[K] Layer K j)

def stay (q : Cluster K) : Motion q := ⟨q.a,q.b,q.c,q.d,q.general,fun _ => rfl⟩

def jets (r : Motion q) := layerAt q.v.w (sites r.a r.b r.c r.d)

theorem symbol_eq (k : ℕ) : symbolKernel r.jets k = symbolKernel q.jets k := by
  ext x
  rw [jets,Cluster.jets,kernel_form,kernel_form,q.v.local_symbol r.general,
    q.v.local_symbol q.general]
  exact SetLike.ext_iff.mp (r.fixed k) _

def identify : Rows r.jets q.v.cutoff ≃ₗ[K] Rows q.jets q.v.cutoff :=
  LinearEquiv.piCongrRight fun i => Submodule.quotEquivOfEq _ _ (r.symbol_eq i.val)

def block (s : Scale K) : Center K V (Targets K q.v.w) where
  outer := F
  jets := r.jets
  cut := q.v.cutoff
  full := q.v.complete r.general _ le_rfl
  basis := EPI.Collision.split r.jets
  scale := s

def drift : V →ₗ[K] Rows q.jets q.v.cutoff :=
  r.identify.toLinearMap.comp ((EPI.Collision.split r.jets).reduced F q.v.cutoff 1)

theorem zero (s : Scale K) (x : V) :
    r.identify ((r.block F s).matrix 0 x) = (q.block F).matrix 0 x := by
  funext j
  rw [Center.matrix,Center.matrix,Scale.constant,Scale.constant]
  change Submodule.quotEquivOfEq _ _ (r.symbol_eq j.val)
    ((EPI.Collision.split r.jets).reduced F q.v.cutoff 0 x j) =
    (EPI.Collision.split q.jets).reduced F q.v.cutoff 0 x j
  rw [Split.central_apply,Split.central_apply,Submodule.mkQ_apply,Submodule.mkQ_apply,
    Submodule.quotEquivOfEq_mk]

theorem linear (s : Scale K) (x : V) :
    r.identify ((r.block F s).matrix 1 x) = s.speed • r.drift F x := by
  rw [Center.first,LinearMap.smul_apply]
  exact map_smul r.identify s.speed ((EPI.Collision.split r.jets).reduced F q.v.cutoff 1 x)

end Motion
end Cluster

end
end EPI.Quartet
