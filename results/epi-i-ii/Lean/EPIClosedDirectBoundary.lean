import EPIEmbeddedCentralCurve
import TauCeti.AlgebraicGeometry.Modules.ClosedImmersion

/-! For a closed immersion, restrict cohomology of a direct image by
pullback followed by the counit. In degree zero this is transposition
of sections. The same map commutes with the connecting morphisms. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y : Scheme.{u}} (g : Y ⟶ X) (N : Y.Modules)

def direct (n : ℕ) : Cohomology ((pushforward g).obj N) n →+ Cohomology N n :=
  (cohomologyMap ((pullbackPushforwardAdjunction g).counit.app N) n).comp
    (g.cohomologyPullback _ n)

theorem element_bijective (M : X.Modules) : Function.Bijective (element (Q := M)) :=
  (cohomologyZeroEquiv M).symm.bijective.comp M.unitHomEquivTop.bijective

def sectionAdj : (unitLine X ⟶ (pushforward g).obj N) ≃ (unitLine Y ⟶ N) :=
  ((pullbackPushforwardAdjunction g).homEquiv (unitLine X) N).symm.trans
    ((pullbackObjUnitIso g).homCongr (Iso.refl N))

theorem direct_element (a : unitLine X ⟶ (pushforward g).obj N) :
    direct g N 0 (element a) = element (sectionAdj g N a) := by
  change cohomologyMap _ _ (g.cohomologyPullback _ _ (element a)) = _
  rw [pull_element,map_element,Category.assoc]
  apply congrArg element
  unfold sectionAdj
  rw [Equiv.trans_apply,Adjunction.homEquiv_symm_apply]
  simp only [Iso.homCongr_apply,Iso.refl_hom,Category.comp_id]

theorem direct_zero : Function.Bijective (direct g N 0) := by
  have e : ⇑(direct g N 0) ∘ element = element ∘ sectionAdj g N :=
    funext (direct_element g N)
  have b : Function.Bijective (⇑(direct g N 0) ∘ element) := by
    rw [e]
    exact (element_bijective N).comp (sectionAdj g N).bijective
  refine ⟨?_,fun x => ?_⟩
  · intro x y
    obtain ⟨u,rfl⟩ := (element_bijective _).2 x
    obtain ⟨v,rfl⟩ := (element_bijective _).2 y
    exact fun q => congrArg element (b.1 (a₁ := u) (a₂ := v) q)
  · obtain ⟨a,ha⟩ := b.2 x
    exact ⟨element a,ha⟩

theorem Hmap_comp {U V W : X.Modules} (s : U ⟶ V) (t : V ⟶ W)
    (n : ℕ) (x : Cohomology U n) :
    cohomologyMap (s ≫ t) n x = cohomologyMap t n (cohomologyMap s n x) :=
  congrArg (fun f : (cohomologyFunctor X n).obj U ⟶ (cohomologyFunctor X n).obj W => f x)
    ((cohomologyFunctor X n).map_comp s t)

theorem direct_natural {M N : Y.Modules} (f : M ⟶ N)
    (n : ℕ) (x : Cohomology ((pushforward g).obj M) n) :
    direct g N n (cohomologyMap ((pushforward g).map f) n x) =
      cohomologyMap f n (direct g M n x) := by
  let c := (pullbackPushforwardAdjunction g).counit
  let x' := g.cohomologyPullback _ n x
  refine (congrArg (cohomologyMap (c.app N) n)
    (g.cohomologyPullback_cohomologyMap ((pushforward g).map f) n x)).trans ?_
  refine (Hmap_comp ((pullback g).map ((pushforward g).map f)) (c.app N) n x').symm.trans ?_
  exact (congrArg (fun q : (pullback g).obj ((pushforward g).obj M) ⟶ N =>
    cohomologyMap q n x') (c.naturality f)).trans (Hmap_comp (c.app M) f n x')

variable [IsClosedImmersion g]

theorem push_exact {S : ShortComplex Y.Modules} (h : S.ShortExact) :
    (S.map (pushforward g)).ShortExact := by
  let _ : Limits.PreservesFiniteColimits (pushforward g) :=
    Functor.preservesFiniteColimits_of_preservesHomology _
  exact h.map_of_exact _

theorem direct_delta {S : ShortComplex Y.Modules} (h : S.ShortExact) (n : ℕ)
    (x : Cohomology ((pushforward g).obj S.X₃) n) :
    direct g S.X₁ (n+1) (cohomologyδ (push_exact g h) n (n+1) rfl x) =
      cohomologyδ h n (n+1) rfl (direct g S.X₃ n x) := by
  let c := (pullbackPushforwardAdjunction g).counit
  let φ : (S.map (pushforward g)).map (pullback g) ⟶ S :=
    ShortComplex.homMk (c.app _) (c.app _) (c.app _) (c.naturality S.f).symm
      (c.naturality S.g).symm
  exact g.cohomologyMap_cohomologyPullback_cohomologyδ (push_exact g h) h φ rfl x

end
end EPI.ExtRow
