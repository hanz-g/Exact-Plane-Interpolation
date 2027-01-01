import EPIPaperICommonCoarseIntegralBranchCharacters

/-! I, §7.5. Descend the pair of Laurent changes to one actual map on the completed stalk of the special sheaf. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. Simultaneous Laurent realization of the mixed node module. -/
open EPI.Incidence.Coble.TwistedNode Pole
attribute [local instance] weightModule
variable {K : Type u} [Field K] {ι : Type}
variable (S : NodeFrame K ι)

def axes (b : Fin 2) (v : S.LocalSections) (j : ι) : LaurentSeries K :=
  seriesIn K (nodeBranch K b (v j).val)

theorem axes_ext {u v : S.LocalSections} (e : ∀ b, axes S b u = axes S b v) : u = v :=
  funext fun j => Subtype.ext (nodeBranch_ext ((seriesIn_injective K) (congrFun (e 0) j))
    ((seriesIn_injective K) (congrFun (e 1) j)))

theorem axes_add (b : Fin 2) (u v : S.LocalSections) :
    axes S b (u+v) = axes S b u + axes S b v := by
  funext j
  simp only [axes,Pi.add_apply,Submodule.coe_add,map_add]

theorem axes_smul (b : Fin 2) (a : SpecialChart K) (u : S.LocalSections) :
    axes S b (a • u) = seriesIn K (PowerSeries.expand S.m S.hm (nodeBranch K b a)) •
      axes S b u := by
  funext j
  rw [axes,Pi.smul_apply,weight_smul,map_mul,nodeCover_branch,map_mul]
  rfl

theorem axes_integral (b : Fin 2) (u : S.LocalSections) (j : ι) :
    AxisValue S.h S.hm (S.R j) b (axes S b u j) :=
  .of_weight S.h S.hm _ (u j)
end

section
/-! I, §7.5. Descend independent Laurent changes preserving the integral characters. -/
open EPI.Incidence.Coble.TwistedNode Pole
attribute [local instance] weightModule
variable {K : Type u} [Field K] {ι : Type}
variable (S : NodeFrame K ι)
variable {S} {T : NodeFrame K ι}

/-- Descent of a pair of changes of basis. The two Laurent maps can
differ and can permute columns independently. -/
theorem change_axes (same : S.m = T.m) (n : ∀ j, T.R j ≠ 0)
    (A : Fin 2 → (ι → LaurentSeries K) →ₗ[LaurentSeries K] (ι → LaurentSeries K))
    (inj : ∀ b, Function.Injective (A b))
    (v : ∀ b, ∀ u : S.LocalSections, ∀ j, AxisValue T.h T.hm (T.R j) b (A b (axes S b u) j)) :
    ∃ f : S.LocalSections →ₗ[SpecialChart K] T.LocalSections,
      Function.Injective f ∧ ∀ b u, axes T b (f u) = A b (axes S b u) := by
  choose g e using fun (u : S.LocalSections) (j : ι) =>
    pair_axis T.h T.hm (T.hr j) (n j) (fun b => A b (axes S b u) j) (fun b => v b u j)
  have r (b : Fin 2) (u : S.LocalSections) :
      axes T b (g u) = A b (axes S b u) := funext fun j => e u j b
  let f : S.LocalSections →ₗ[SpecialChart K] T.LocalSections :=
    { toFun := g
      map_add' := fun x y => axes_ext T fun b => by
        rw [r,axes_add,axes_add,r,r,map_add]
      map_smul' := fun a x => axes_ext T fun b => by
        change axes T b (g (a • x)) = axes T b (a • g x)
        rw [r,axes_smul,axes_smul,r,_root_.map_smul]
        have w : PowerSeries.expand S.m S.hm = (PowerSeries.expand T.m T.hm :
            PowerSeries K →ₐ[K] PowerSeries K) := by congr
        rw [w] }
  refine ⟨f,?_,r⟩
  intro x y e
  exact axes_ext S fun b => inj b (by rw [← r,← r];exact congrArg (axes T b) e)
end

section
/-! I, §7.5. A genuine map of the completed special stalk with the transformed restriction formula. -/
open EPI.Incidence.Coble.TwistedNode Pole
attribute [local instance] weightModule
variable {K : Type u} [Field K] {ι : Type}
open FirstRank (CompletedNode)
variable {k : ℕ} (c : CompletedNode K M x k)
  {T : NodeFrame K (Fin (k+1))}

theorem change_completed (same : c.s.m = T.m) (n : ∀ j, T.R j ≠ 0)
    (A : Fin 2 → (Fin (k+1) → LaurentSeries K) →ₗ[LaurentSeries K] (Fin (k+1) → LaurentSeries K))
    (inj : ∀ b, Function.Injective (A b))
    (v : ∀ b, ∀ u : c.s.LocalSections, ∀ j, AxisValue T.h T.hm (T.R j) b (A b (axes c.s b u) j)) :
    ∃ d : CompletedNode K M x k, d.e = c.e ∧ d.s = T ∧
      ∀ {U : X.Opens} (hx : x ∈ U) (b : Fin 2) (z : Γ(M,U)) (j : Fin (k+1)),
        seriesIn K (d.atEnd hx b j z) =
          A b (fun i => seriesIn K (c.atEnd hx b i z)) j := by
  obtain ⟨g,gi,w⟩ := change_axes same n A inj v
  let d : CompletedNode K M x k := ⟨c.e,T,g.comp c.map,gi.comp c.inj⟩
  refine ⟨d,rfl,rfl,?_⟩
  intro U hx b z j
  exact congrFun (w b (c.complete hx z)) j
end

end
end EPI.FastChain.Coarse
