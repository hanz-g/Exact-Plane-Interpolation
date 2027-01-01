import EPIEllipticProductTestThreeSystems

/-! The rank of a finite jet on a single space of series persists after extension to an arbitrary field. No topology on the larger field is required. -/
namespace EPI.Elliptic.ProductTest
noncomputable section
set_option autoImplicit false
open PowerSeries LinearMap Module TateLine
open scoped TensorProduct Classical Pointwise
variable {K S : Type*} [Field K] [Field S] [Algebra K S]
    {V : Type*} [AddCommGroup V] [Module K V] {r : ℕ}
    {U W : Submodule K (PowerSeries K)}

def singleRow (F : V →ₗ[K] PowerSeries K) : V →ₗ[K] Rows K 0 := LinearMap.pi fun _ => F

def extendedMap (S : Type*) [Field S] [Algebra K S] (F : V →ₗ[K] PowerSeries K) :
    (S ⊗[K] V) →ₗ[S] PowerSeries S := (LinearMap.proj 0).comp (extendRows S (singleRow F))

theorem extendedMap_pure (F : V →ₗ[K] PowerSeries K) (s : S) (x : V) :
    extendedMap S F (s ⊗ₜ[K] x) = s • PowerSeries.map (algebraMap K S) (F x) :=
  extendRows_tmul (singleRow F) s x 0

theorem extendedMap_faithful (F : V →ₗ[K] PowerSeries K)
    (e : ∀ v, X^r ∣ F v → v = 0) (z : S ⊗[K] V) (h : X^r ∣ extendedMap S F z) : z = 0 := by
  have g : Function.Injective (readJet (fun _ => (r:ℤ)) (singleRow F)) := by
    apply ker_eq_bot.mp
    rw [ker_eq_bot']
    intro v k
    apply e
    rw [X_pow_dvd_iff]
    intro i j
    exact (mem_readJet _ _ v).mp (mem_ker.mpr k) 0 i (by exact_mod_cast j)
  apply extend_injective S g
  rw [map_zero,← LinearMap.mem_ker,mem_readJet]
  intro i m l
  rw [show i = 0 by omega]
  exact X_pow_dvd_iff.mp h m (by exact_mod_cast l)

theorem extendedMap_range (S : Type*) [Field S] [Algebra K S]
    (F : V →ₗ[K] PowerSeries K) :
    LinearMap.range (extendedMap S F) = extendedLine S (LinearMap.range F) := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
    | tmul s x =>
      rw [extendedMap_pure]
      exact Submodule.smul_mem _ s (Submodule.subset_span ⟨F x,LinearMap.mem_range_self F x,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨y,⟨x,rfl⟩,rfl⟩
  exact ⟨(1:S) ⊗ₜ[K] x,by rw [extendedMap_pure,one_smul]⟩

end
end EPI.Elliptic.ProductTest
