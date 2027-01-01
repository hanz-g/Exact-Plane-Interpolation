import EPIActualNormalBundle
import EPIActualTwoBoundaryMaps

/-! A rigid plane system on the chosen strict surface has only one
divisor. We keep the section itself, its exact marked equation under
the H⁰ identification, and the map inducing the H¹ comparison. -/
namespace EPI.ActualNormalConnecting
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open EPI.Incidence EPI.Incidence.Marked EPI.Incidence.Coble
open EPIOneMarkedRees EPI.PolynomialJet Module
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}}

structure Realized (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] (M : X.Modules) where
  frames : HasNativeCofinalFrames M
  section₀ : Γ(M,⊤)
  nz : section₀ ≠ 0
  rank : finrank k Γ(M,⊤) = 1
  cartier : (cut frames section₀).IsEffectiveCartier
  iso : restricted (cut frames section₀) M ≅ normal (cut frames section₀)
  rigid : Subsingleton (Cohomology (normal (cut frames section₀)) 0)
  compare : ∀ n : ℕ, Function.Bijective (toNormal k (cut frames section₀) M iso (n+1))
  higher : ∀ n : ℕ, Subsingleton (Cohomology (normal (cut frames section₀)) (n+2))

namespace Realized
variable [X.Over (Spec (CommRingCat.of k))] {M : X.Modules} (C : Realized k M)

abbrev ideal := cut C.frames C.section₀
abbrev group := Cohomology (normal C.ideal) 1

def read :
    let _ := overClosed k C.ideal
    Cohomology M 1 ≃ₗ[k] C.group := by
  let _ := overClosed k C.ideal
  exact LinearEquiv.ofBijective (toNormal k C.ideal M C.iso 1) (C.compare 0)

theorem read_apply (z : Cohomology M 1) :
    C.read z = toNormal k C.ideal M C.iso 1 z := rfl

end Realized

variable {p : Ten → k × k} {u : X ⟶ Plane k} {d : Div} {f : R k}

abbrev overStrict (u : X ⟶ Plane k) : X.Over (Spec (CommRingCat.of k)) := ⟨u ≫ ground k⟩

theorem realize (w : both (ground k) (marks p) p (twist k) u)
    (r : Higher (marks p) u) (t : Actual p d f) (a : h0 p d = 1) :
    let _ := overStrict u
    ∃ (C : Realized k (strictLine p d u))
      (e : Γ(strictLine p d u,⊤) ≃ₗ[k] sections p d), (e C.section₀).val = f := by
  let _ := overStrict u
  let _ : IsIntegral X := r.1
  let M := strictLine p d u
  obtain ⟨⟨g⟩,_,_⟩ := w d.1.toNat (ordersOf d)
  let e : Γ(M,⊤) ≃ₗ[k] sections p d := g.trans (systemEquiv (ordersOf d) p d.1.toNat)
  let z : sections p d := ⟨f,t.mem⟩
  let s : Γ(M,⊤) := e.symm z
  have hs : s ≠ 0 := by
    intro h
    have y := (e.apply_symm_apply z).symm.trans ((congrArg e h).trans (map_zero e))
    exact t.nz (congrArg Subtype.val y)
  have hm : finrank k Γ(M,⊤) = 1 :=
    e.finrank_eq.trans ((h0_eq t.effective.1).symm.trans a)
  have hM : HasNativeCofinalFrames M := (r.plane d.1.toNat (ordersOf d)).1
  obtain ⟨j⟩ := normal_iso hM hs
  have q := acyclic w r
  refine ⟨⟨hM,s,hs,hm,(divisor hM hs).1,j,rigid_normal k q hM hm hs,
    toNormal_bijective k q hM hs j,fun n => ?_⟩,e,congrArg Subtype.val (e.apply_symm_apply z)⟩
  let _ : Subsingleton (Cohomology M (n+2)) := (r.plane d.1.toNat (ordersOf d)).2 n
  exact (toNormal_bijective k q hM hs j (n+1)).surjective.subsingleton

end
end EPI.ActualNormalConnecting
