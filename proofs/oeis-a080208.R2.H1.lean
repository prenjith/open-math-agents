import OMAReductions.R_oeis_a080208_R2

-- Step oeis-a080208.R2.H1: hypothesis H1 of reduction oeis-a080208.R2
-- Credit: @prenjith
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 4 → ∃ k : ℕ, Nat.Prime ((k + 1) ^ (2 ^ n) + k ^ (2 ^ n))
-- Witness k = 1 for every n: 2^(2^n) + 1 is 5, 17, 257, 65537, the Fermat primes F1..F4.

theorem OMA.solution : OMA.R_oeis_a080208_R2.H1 := by
  intro n hn hn4
  refine ⟨1, ?_⟩
  interval_cases n <;> norm_num
