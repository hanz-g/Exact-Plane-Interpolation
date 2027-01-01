import EPIEllipticBinaryReflection

/-! At either side of a shift the reflected terms differ by a fixed monomial. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {u v : ℤ → LaurentSeries K} {c : ℤ → ℤ → LaurentSeries K}


theorem of_slide {r : L₀} {e : ℤ} (a : ∀ i, u (-i) = u i) (b : ∀ i, v (-i) = v i)
    (s : ∀ d, u (d+n) = r * (parameter K).val ^ ((t:ℤ)*(2*d+e)) * v d) :
    Mirror t n u := by
  refine ⟨a,?_⟩
  intro d
  rw [s,← a (d-n),show -(d-(n:ℤ)) = -d+n by omega,s,b,
    show (t:ℤ)*(2*d+e) = 4*(t:ℤ)*d+(t:ℤ)*(2*(-d)+e) by ring,
    zpow_add₀ (parameter K).ne_zero]
  ring

theorem column_mirror (p : 0 < t) (i : Fin (n+1)) :
    Mirror t n (fun d => includePS K (column K t n i d)) := by
  apply of_slide (r:=1) (e:=n) (v:=fun d => includePS K (column K t n i.rev d))
  · intro d; rw [(paired p i).even]
  · intro d; rw [(paired p i.rev).even]
  intro d
  rw [one_mul]
  have h := (paired (K:=K) p i.rev).slide d
  rwa [Fin.rev_rev] at h

end
end EPI.Elliptic.Binary
