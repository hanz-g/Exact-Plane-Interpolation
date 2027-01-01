import BiranIIPlace

/-! Glue over every second chart, even where some or all of the
    chosen marks lie in the overlap. Incidences are not supplied by hand. -/
namespace BiranII
noncomputable section
variable {K A B L ι : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [Field L] [Algebra K L] [Algebra A L] [Algebra B L]
  [IsScalarTower K B L] (x : ι → A →ₐ[K] K) (n : ι → ℕ) (v : L)

def occurrences (B L : Type*) [CommRing B] [Algebra K B] [Field L] [Algebra A L] [Algebra B L] :=
  {z : ι × (B →ₐ[K] K) // mutualPlace (x z.1) z.2 L}

def secondary (B : Type*) [CommRing B] [Algebra K B] [Algebra B L] [IsScalarTower K B L]
    (v : L) : Submodule K L :=
  revisedChart (fun z : occurrences x B L => z.val.2) v (fun z => n z.val.1)

def regularTransition (A B : Type*) [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [Algebra A L] [Algebra B L] (v : L) : Prop :=
  ∀ (p : A →ₐ[K] K) (q : B →ₐ[K] K), mutualPlace p q L → stalkOrder q 0 v

theorem secondary_lift [IsFractionRing B L]
    (h : regularTransition (K := K) A B v) {a : A} (ha : ∀ i, a ∈ atPoint (x i) ^ n i)
    (z : L) (hz : algebraMap A L a = z) (he : z ∈ chartSections K B v) :
    z ∈ secondary x n B v :=
  revised_lift x n (fun z : occurrences x B L => z.val.1) (fun z => z.val.2) v
    (fun z => z.property.1) (fun z => h _ _ z.property) ha z hz he

theorem secondary_down [CharZero K] [IsDomain B] [IsNoetherianRing B]
    [IsIntegrallyClosed B] [IsFractionRing A L] [IsFractionRing B L] (T : Frame K A) :
    secondary x n B v ≤ chartSections K B v :=
  revised_descent (fun z : occurrences x B L => z.val.2) v (fun z => n z.val.1)
    (fun z => point_nonzero _ _ T z.property.1)

end
end BiranII
