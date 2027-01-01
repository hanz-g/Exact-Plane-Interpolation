import EPI.SexticCharacters

namespace EPI.Sextic.Sample
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def width2 : Fin 5 → ℕ := ![524,523,524,524,523]

theorem columns2 : ∀ j : Fin 5, Fintype.card (Monomials 118 21 j.val) = width2 j := by
  decide +kernel

theorem rows2 : (tests 8 114).length = 308 := by decide +kernel

end EPI.Sextic.Sample
