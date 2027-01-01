import BiranIIJetAction
import BiranIIRowRescale
import BiranIITangentPoints

/-! The coefficient of u^r in the order-s Hasse jet at u·p comes
    precisely from homogeneous degree r+s of the germ. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  (F : ∀ j, V →ₗ[K] Layer K j) (n : ι → ℕ) (p : ι → K × K)

def movingJet (r : ℕ) : V →ₗ[K] Targets K n :=
  LinearMap.pi fun i => LinearMap.pi fun s =>
    (hasseLayer (p i) (r+s.val) s.val).comp (F (r+s.val))

def jetPart (i : ι) (s : Fin (n i)) : Targets K n →ₗ[K] Layer K s.val :=
  (proj s : Lower K (n i) →ₗ[K] Layer K s.val).comp (proj i : Targets K n →ₗ[K] Lower K (n i))

theorem moving_value (i : ι) (s : Fin (n i)) (r : ℕ) (x : V) :
    movingJet F n p r x i s = hasseLayer (p i) (r+s.val) s.val (F (r+s.val) x) := rfl

theorem tangent_early (a b t : K) (ht : t ≠ 0) (i : ι) (s : Fin (n i)) (j : ℕ)
    (hj : j < s.val) (x : V) :
    jetPart n i s (tangentFamily F (layerAt n p) a b t ht j x) = 0 :=
  high_jet (p i) hj ((binaryMotion (j+1) a b t ht).symm (F j x))

theorem tangent_late [Infinite K] (a b t : K) (ht : t ≠ 0) (i : ι) (s : Fin (n i)) (r : ℕ) :
    (jetPart n i s).comp (tangentFamily F (layerAt n p) a b t ht (r+s.val)) =
      (binaryMotion (s.val+1) a b t ht).symm.toLinearMap.comp
        ((jetPart n i s).comp (movingJet F n ((pointMotion a b t ht).symm ∘ p) r)) := by
  apply LinearMap.ext
  intro x
  exact hasse_transport (represents_symm (point_motion _ a b t ht))
    (represents_symm (point_motion s.val a b t ht)) (p i) (F (r+s.val) x)

end
end BiranII
