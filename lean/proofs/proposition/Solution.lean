import Target

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def binarySum (n : ℕ) : ℕ := (Nat.digits 2 n).sum

private theorem binarySum_double (n : ℕ) : binarySum (2 * n) = binarySum n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · simp [binarySum, Nat.digits_base_mul (by decide : 1 < 2) hn]

private theorem binarySum_double_add_one (n : ℕ) :
    binarySum (2 * n + 1) = binarySum n + 1 := by
  unfold binarySum
  rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < 2 * n + 1)]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv]
  simp [add_comm]

-- Incrementing clears one trailing binary one for each factor of two in n + 1.
private theorem binarySum_succ (n : ℕ) :
    binarySum (n + 1) + padicValNat 2 (n + 1) = binarySum n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let k := n / 2
    have hk : n = 2 * k ∨ n = 2 * k + 1 := by dsimp [k]; omega
    rcases hk with hn | hn
    · have hv : padicValNat 2 (2 * k + 1) = 0 :=
        padicValNat.eq_zero_of_not_dvd (by omega)
      rw [hn, binarySum_double_add_one, binarySum_double, hv, add_zero]
    · have hlt : k < n := by omega
      have hv : padicValNat 2 (2 * (k + 1)) = 1 + padicValNat 2 (k + 1) := by
        rw [padicValNat.mul (by decide) (Nat.succ_ne_zero k), padicValNat_self]
      rw [hn, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        binarySum_double, binarySum_double_add_one, hv]
      have h := ih k hlt
      omega

private theorem binarySum_pos {n : ℕ} (hn : 0 < n) : 0 < binarySum n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n % 2 = 0
    · have h : n = 2 * (n / 2) := by omega
      calc
        0 < binarySum (n / 2) := ih (n / 2) (by omega) (by omega)
        _ = binarySum n := (h.symm ▸ binarySum_double (n / 2)).symm
    · have h : n = 2 * (n / 2) + 1 := by omega
      conv_rhs => rw [h, binarySum_double_add_one]
      omega

private theorem binarySum_one {n : ℕ} (hn : 0 < n) :
    binarySum n = 1 ↔ ∃ e : ℕ, n = 2 ^ e := by
  constructor
  · intro hs
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases he : n % 2 = 0
      · have hn' : n = 2 * (n / 2) := by omega
        have hs' : binarySum (n / 2) = 1 := by
          calc
            binarySum (n / 2) = binarySum (2 * (n / 2)) := (binarySum_double _).symm
            _ = binarySum n := congrArg binarySum hn'.symm
            _ = 1 := hs
        obtain ⟨e, he⟩ := ih (n / 2) (by omega) (by omega) hs'
        exact ⟨e + 1, by rw [pow_succ', ← he]; exact hn'⟩
      · have hn' : n = 2 * (n / 2) + 1 := by omega
        have hs' : binarySum (n / 2) + 1 = 1 := by
          calc
            binarySum (n / 2) + 1 = binarySum (2 * (n / 2) + 1) :=
              (binarySum_double_add_one _).symm
            _ = binarySum n := congrArg binarySum hn'.symm
            _ = 1 := hs
        have hz : n / 2 = 0 := by
          by_contra h
          have := binarySum_pos (Nat.pos_of_ne_zero h)
          omega
        exact ⟨0, by simp; omega⟩
  · rintro ⟨e, rfl⟩
    clear hn
    induction e with
    | zero => decide
    | succ e ih => rwa [pow_succ', binarySum_double]

private theorem catalan_valuation (m : ℕ) :
    padicValNat 2 (catalan m) + 1 = binarySum (m + 1) := by
  have hchoose := @sub_one_mul_padicValNat_choose_eq_sub_sum_digits' 2 m m inferInstance
  have hcentral : padicValNat 2 (Nat.centralBinom m) = binarySum m := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    have hd : binarySum (m + m) = binarySum m := by
      simpa only [two_mul] using binarySum_double m
    change padicValNat 2 ((m + m).choose m) = binarySum m
    change (2 - 1) * padicValNat 2 ((m + m).choose m) =
      binarySum m + binarySum m - binarySum (m + m) at hchoose
    rw [hd] at hchoose
    omega
  have hc : catalan m ≠ 0 := by
    intro h
    have heq := succ_mul_catalan_eq_centralBinom m
    rw [h, mul_zero] at heq
    exact Nat.centralBinom_ne_zero m heq.symm
  rw [← succ_mul_catalan_eq_centralBinom,
    padicValNat.mul (Nat.succ_ne_zero m) hc] at hcentral
  have h := binarySum_succ m
  change padicValNat 2 (m + 1) + padicValNat 2 (catalan m) = binarySum m at hcentral
  calc
    padicValNat 2 (catalan m) + 1 = binarySum (m + 1) := by omega

theorem wishpool_solution : wishpool_target_prop := by
  intro m
  have hc : catalan m ≠ 0 := by
    intro h
    have heq := succ_mul_catalan_eq_centralBinom m
    rw [h, mul_zero] at heq
    exact Nat.centralBinom_ne_zero m heq.symm
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd, dvd_iff_padicValNat_ne_zero hc, not_not,
    ← binarySum_one (Nat.succ_pos m)]
  change padicValNat 2 (catalan m) = 0 ↔ binarySum (m + 1) = 1
  rw [← catalan_valuation m]
  omega
