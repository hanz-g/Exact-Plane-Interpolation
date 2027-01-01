import EPIDiskReduction

/-! A k-linear comparison with the actual kernel over k[[t]]/(t^(w+1)). -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open EPI.Incidence.Coble.Normal PowerSeries Module
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K]
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {b : Ten → PowerSeries K × PowerSeries K} {w : ℕ}

def truncate (K : Type u) [Field K] (D : Div) (w : ℕ) :
    Rows K D w →ₗ[K] (CoeffCol D → Base K w) :=
  (reduce K D w).comp (restoreRows K D w)

theorem truncate_pack (z : CoeffCol D → PowerSeries K) :
    truncate K D w (packRows K D w z) = reduce K D w z :=
  (cut_eq _ z).mpr (rows_split _)

theorem truncate_inj : Function.Injective (truncate K D w) := by
  intro u v h
  have q := (cut_eq (D:=D) (w:=w) _ _).mp h
  rwa [rows_split,rows_split] at q

theorem truncate_mem (z : Rows K D w) :
    truncate K D w z ∈ LinearMap.ker (jetRows D (marks b w)) ↔ z ∈ jetSpace D b w := by
  constructor
  · intro h
    exact ⟨_,(projection (D:=D) (b:=b) (w:=w) (restoreRows K D w z)).mp h,rows_split _⟩
  · rintro ⟨x,hx,rfl⟩
    rw [truncate_pack]
    exact (projection _).mpr hx

def rowsEquiv (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :
    jetSpace D b w ≃ₗ[K] LinearMap.ker (jetRows D (marks b w)) :=
  LinearEquiv.ofBijective
    (((truncate K D w).comp (jetSpace D b w).subtype).codRestrict
      ((LinearMap.ker (jetRows D (marks b w))).restrictScalars K)
      (fun z => (truncate_mem _).mpr z.property)) (by
    constructor
    · intro z y h
      exact Subtype.ext (truncate_inj (D:=D) (w:=w) (congrArg Subtype.val h))
    · rintro ⟨y,hy⟩
      choose z hz using fun i => Ideal.Quotient.mk_surjective (y i)
      have e : reduce K D w z = y := funext hz
      have m : packRows K D w z ∈ jetSpace D b w :=
        (truncate_mem _).mp (by rw [truncate_pack,e]; exact hy)
      exact ⟨⟨_,m⟩,Subtype.ext ((truncate_pack z).trans e)⟩)

end
end EPI.Incidence.Coble.TwoWeights.Disk
