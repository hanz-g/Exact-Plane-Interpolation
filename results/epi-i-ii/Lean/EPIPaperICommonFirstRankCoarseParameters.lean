import EPIPaperICommonFirstRankMixedGerms

/-! I, §7.1. Recover the actual Laurent coordinates from the bare coarse parameter and reciprocal parameter at infinity. -/

namespace EPI.FastChain.FirstRank
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (openAlgebra write flag nested)
open LineCover EPI.Moment
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {U : X.Opens}
  {M : X.Modules} {m : ℕ} {w : ℕ → ℕ}
attribute [local instance] openAlgebra

section
/-! I, §7.1. Check the coordinate first on the coarse branch and invert it at the fourth point. -/
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap shrink semilinear_coordinates)
variable {z : Fin 3 → K} {O N W : X.Opens}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {D : Frame M U (Fin (m+1))} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)}
variable {σ : RatFunc K →+* LaurentSeries K}
variable {p : Γ(X,N)} {ρ : Γ(X,N) →+* PowerSeries K}

def Bare (k : W ⟶ N) (β : Γ(X,N) →+* PowerSeries K)
    (y : Γ(X,W)) (v : PowerSeries K) : Prop :=
  ∃ a f, β a ≠ 0 ∧ baseMap k a * y = baseMap k f ∧ β a * v = β f

theorem Bare.ramify {β : Γ(X,N) →+* PowerSeries K} {k : W ⟶ N}
    {y : Γ(X,W)} {v : PowerSeries K} {d : ℕ} {u : LaurentSeries K}
    (h : Bare k β y v) (hd : d ≠ 0)
    (e : ∀ t, ρ t = PowerSeries.expand d hd (β t))
    (q : u = seriesIn K (PowerSeries.expand d hd v)) :
    FractionAt k ρ y u := by
  obtain ⟨a,f,n,r,s⟩ := h
  refine ⟨a,f,?_,r,?_⟩
  · rw [e]
    exact fun z => n (EPI.Incidence.Coble.TwistedNode.expand_injective hd
      (z.trans (map_zero _).symm))
  rw [e,q,← map_mul,← map_mul,s,e]

theorem fraction_reverse {k : W ⟶ N} {y v : Γ(X,W)} {u t : LaurentSeries K}
    (h : FractionAt k ρ y u) (a : y*v = 1) (b : u*t = 1) :
    FractionAt k ρ v t := by
  obtain ⟨r,f,n,q,e⟩ := h
  refine ⟨f,r,?_,?_,?_⟩
  · intro z
    have v := mul_ne_zero (show seriesIn K (ρ r) ≠ 0 from
      fun w => n (seriesIn_injective K (w.trans (map_zero _).symm))) (left_ne_zero_of_mul_eq_one b)
    exact v (by rw [e,z,map_zero])
  · rw [← q,mul_assoc,a,mul_one]
  rw [← e,mul_assoc,b,mul_one]
end

section
/-! I, §7.1. For the three finite points read X in the local Taylor coordinate. For the last, use only X inverse. -/
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap shrink semilinear_coordinates)
variable {z : Fin 3 → K} {O N W : X.Opens}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {D : Frame M U (Fin (m+1))} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)}
variable {σ : RatFunc K →+* LaurentSeries K}
variable {p : Γ(X,N)} {ρ : Γ(X,N) →+* PowerSeries K}
open IsLocalRing Specialization EPI.Incidence.Coble.TwistedNode
attribute [local instance] weightModule
variable {x : X} {ι : Type}
namespace CompletedNode
variable (c : CompletedNode K M x m) {j : W ⟶ O} {k : W ⟶ N} {hx : x ∈ N} {b : Fin 2}

def coarse (hx : x ∈ N) (b : Fin 2) : Γ(X,N) →+* PowerSeries K :=
  (nodeBranch K b).toRingHom.comp (c.germs hx)

theorem at_finite {c : CompletedNode K M x m} (a : K) {p : Polynomial K} {y : Γ(X,W)}
    (h : Bare k (c.coarse hx b) y (atPoint a p)) :
    FractionAt k (c.branch hx b) y (finiteSeries c.s.hm a (rat p)) :=
  h.ramify c.s.hm (c.branch_eq hx b) (finite_polynomial c.s.hm a p)

theorem at_constant {c : CompletedNode K M x m} {t : K} {y : Γ(X,W)}
    (h : Bare k (c.coarse hx b) y (atPoint 0 (Polynomial.C t))) :
    FractionAt k (c.branch hx b) y (infinitySeries K c.s.hm (rat (Polynomial.C t))) := by
  have v := DFunLike.congr_fun (infinity_chart c.s.hm K).constants t
  apply h.ramify c.s.hm (c.branch_eq hx b)
  exact v.symm

theorem at_infinity {c : CompletedNode K M x m} {r y : Γ(X,W)}
    (h : Bare k (c.coarse hx b) y PowerSeries.X) (q : y*r = 1) :
    FractionAt k (c.branch hx b) r (infinitySeries K c.s.hm (rat Polynomial.X)) := by
  have e : finiteMap c.s.hm (0:K) Polynomial.X =
      PowerSeries.expand c.s.m c.s.hm PowerSeries.X :=
    (origin_param c.s.hm K).trans (PowerSeries.expand_X _ _).symm
  exact fraction_reverse (h.ramify c.s.hm (c.branch_eq hx b) (congrArg (seriesIn K) e)) q
    (infinity_chart c.s.hm K).symm.inverse

end CompletedNode
end

end
end EPI.FastChain.FirstRank
