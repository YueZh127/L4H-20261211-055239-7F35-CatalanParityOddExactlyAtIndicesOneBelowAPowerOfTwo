import Mathlib

-- Lemma 3 (Catalan parity): for every m ∈ ℕ, C_m = binom(2m, m)/(m+1) is odd
-- iff m + 1 is a power of two.  Mathlib's `catalan m` equals
-- `Nat.centralBinom m / (m + 1)` (lemma `catalan_eq_centralBinom_div`), an exact division.
def wishpool_target_prop : Prop :=
  ∀ m : ℕ, Odd (catalan m) ↔ ∃ e : ℕ, m + 1 = 2 ^ e
