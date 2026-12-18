import OMAReductions.R_oeis_a080208_R2

-- Step oeis-a080208.R2.H1: hypothesis H1 of reduction oeis-a080208.R2
-- Credit: @prenjith
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 5 → ∃ k : ℕ, Nat.Prime ((k + 1) ^ (2 ^ n) + k ^ (2 ^ n))
-- n ≤ 4: k = 1 gives the Fermat primes 5, 17, 257, 65537 (norm_num).
-- n = 5: k = 8 gives p = 9^32 + 8^32 = 3512911982806776822251393039617. Its primality is a
-- Lucas certificate (Mathlib's `lucas_primality`) with p - 1 = 2^8 · 3^2 · q28, chained through
-- q28 = 1524701381426552440213278229, q18 = 330444912661629719 and q13 = 3217637272991.
-- The modular powers are computed by a fuelled square-and-multiply `pmf`, proved equal to
-- `b ^ e % m` and evaluated with `decide +kernel` (kernel-checked; no native_decide).
namespace OMA.A080208Cert

/-- `pmf m b f e = b ^ e % m` when `e < 2 ^ f` (square-and-multiply with fuel `f`). -/
def pmf (m b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then pmf m b f (e / 2) * pmf m b f (e / 2) % m * b % m
    else pmf m b f (e / 2) * pmf m b f (e / 2) % m

theorem pmf_eq (m b : ℕ) : ∀ f e, e < 2 ^ f → pmf m b f e = b ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; simp at he; subst he; simp [pmf]
  | succ f ih =>
    intro e he
    have hh : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    have hsq : b ^ (e / 2) % m * (b ^ (e / 2) % m) % m = b ^ (e / 2 + e / 2) % m := by
      rw [pow_add, Nat.mul_mod]; simp
    unfold pmf
    rw [ih _ hh]
    split_ifs with h0 h1
    · simp [h0]
    · rw [hsq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ]
      congr 2; omega
    · rw [hsq]; congr 2; omega

/-- Lucas primality certificate with a complete list `fs` of prime factors of `p - 1`. -/
theorem cert (p a f : ℕ) (fs : List ℕ) (hprimes : ∀ q ∈ fs, q.Prime)
    (h : 1 < p ∧ p ≤ 2 ^ f ∧ fs.prod = p - 1 ∧ pmf p a f (p - 1) = 1 ∧
      ∀ q ∈ fs, pmf p a f ((p - 1) / q) ≠ 1) : p.Prime := by
  obtain ⟨hp, hf, hprod, h1, h2⟩ := h
  have key : ∀ e, e < p → (((a : ZMod p) ^ e = 1) ↔ pmf p a f e = 1) := by
    intro e he
    rw [pmf_eq p a f e (by omega), ← Nat.cast_pow, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.mpr (by omega)]
  apply lucas_primality p (a : ZMod p) ((key _ (by omega)).2 h1)
  intro q hq hdvd
  rw [← hprod] at hdvd
  obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_prod_iff).1 hdvd
  have : q = r := (Nat.prime_dvd_prime_iff_eq hq (hprimes r hr)).1 hqr
  subst this
  rw [ne_eq, key _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  exact h2 q hr

end OMA.A080208Cert

open OMA.A080208Cert

private theorem p13 : Nat.Prime 3217637272991 :=
  cert 3217637272991 7 64 [2, 5, 7, 233, 769, 256541]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem p18 : Nat.Prime 330444912661629719 :=
  cert 330444912661629719 7 64 [2, 51349, 3217637272991]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro q (rfl | rfl | rfl)
      · norm_num
      · norm_num
      · exact p13)
    (by decide +kernel)

private theorem p28 : Nat.Prime 1524701381426552440213278229 :=
  cert 1524701381426552440213278229 6 128 [2, 2, 3, 3, 13, 29, 109, 3119, 330444912661629719]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact p18)
    (by decide +kernel)


private theorem p31 : Nat.Prime 3512911982806776822251393039617 :=
  cert 3512911982806776822251393039617 5 128 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 1524701381426552440213278229]
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact p28)
    (by decide +kernel)

theorem OMA.solution : OMA.R_oeis_a080208_R2.H1 := by
  intro n hn hn5
  interval_cases n
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · refine ⟨8, ?_⟩
    rw [show (8 + 1) ^ 2 ^ 5 + 8 ^ 2 ^ 5 = 3512911982806776822251393039617 by norm_num]
    exact p31
