import OMAStatements.S_oeis_a080208

-- Reduction oeis-a080208.R2 of oeis-a080208.
-- Credit: @prenjith
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range 1 ≤ n ≤ 4, where k = 1 gives the Fermat primes 5, 17, 257, 65537.
-- H2 is the open tail n ≥ 5 (least witnesses by a strong-probable-prime search: n = 5 → k = 8,
-- n = 6 → k = 95, n = 7 → k = 31, n = 8 → k = 85; these are not proved prime here).

namespace OMA.R_oeis_a080208_R2

open OMA.S_oeis_a080208

/-- Finite range: the statement for `1 ≤ n ≤ 4` (witness `k = 1`, the Fermat primes). -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 4 → ∃ k : ℕ, Nat.Prime ((k + 1) ^ (2 ^ n) + k ^ (2 ^ n))

/-- Open tail: the statement for every `n > 4`. -/
def H2 : Prop := ∀ n : ℕ, 4 < n → ∃ k : ℕ, Nat.Prime ((k + 1) ^ (2 ^ n) + k ^ (2 ^ n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080208.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 4
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a080208_R2
