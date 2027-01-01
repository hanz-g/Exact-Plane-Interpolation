import EPI.RigidityOperator

/-! The special kernel embeds in the previously computed fixed kernel. All global jet rows are included in this comparison. -/
namespace EPI.Incidence.Coble.Rigidity
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {z z' : Cols → K}

theorem jets (q : operator s 0 z = 0) :
    Jets s.sextic (direction s.velocity s.sextic) (stack z) (aux z) := by
  have h : extract Seam.sizes ((freeze s z).rows 0) = 0 := funext fun i => congrFun q (.inr i)
  rw [center_rows,extract_zero] at h
  exact fun i => ⟨short_inflate _ i,h i⟩

def reduce (s : Data K) : LinearMap.ker (operator s 0) →ₗ[K] Fixed s.sites where
  toFun z := (z.val (.inl 0),fun i =>
    ⟨inputs K z.val i.succ,layered (LinearMap.mem_ker.mp z.property) i.succ⟩,
    fun i => z.val (.inr (.inr i)))
  map_add' z w := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact funext fun i => Subtype.ext (congrFun (map_add (inputs K) z.val w.val) i.succ)
  map_smul' c z := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact funext fun i => Subtype.ext (congrFun (map_smul (inputs K) c z.val) i.succ)

variable [CharZero K]

theorem dropped (v : s.sites = site (point e)) (a : Nodal (point e) s.sextic)
    (t : Aligned (point e) (direction s.velocity s.sextic))
    (z₀ : LinearMap.ker (operator s 0)) : z₀.val (.inl 1) = 0 := by
  have k := LinearMap.mem_ker.mp z₀.property
  have m := layered k
  rw [v] at m
  exact line_forced e a t _ (z₀.val (.inl 0)) (w:=stack z₀.val)
    (by simp only [stack,Fin.cases_zero]) m (jets k)

theorem entries_eq (v : s.sites = site (point e)) (a : Nodal (point e) s.sextic)
    (t : Aligned (point e) (direction s.velocity s.sextic))
    (z₀ : LinearMap.ker (operator s 0)) :
    entries _ (reduce _ z₀) = stack z₀.val := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [entries_zero]
    simp only [stack,Fin.cases_zero,dropped v a t z₀,map_zero,zero_mul,zero_add]
    rfl
  rw [entries_succ]
  rfl

theorem reduced (v : s.sites = site (point e)) (a : Nodal (point e) s.sextic)
    (t : Aligned (point e) (direction s.velocity s.sextic))
    (z₀ : LinearMap.ker (operator s 0)) :
    reduce s z₀ ∈ LinearMap.ker (fixedMap s.sites s.sextic (direction s.velocity s.sextic)) := by
  rw [LinearMap.mem_ker,fixed_iff,entries_eq v a t]
  exact jets (LinearMap.mem_ker.mp z₀.property)

end
end EPI.Incidence.Coble.Rigidity
