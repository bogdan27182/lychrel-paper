import Lychrel.Basic

/-!
# Theorem 3: the last increase in length

On a length-preserving addition the outer sum `q` (units digit plus leading digit)
is at most `b - 1` and at least doubles. As `q ≥ 1` for every positive integer, a run
of consecutive length-preserving additions has length at most `⌈log₂ b⌉`
(`Nat.clog 2 b`). Hence the final digit gain of any orbit is followed by at most
`⌈log₂ b⌉` additions, which is Theorem 3 of the paper.
-/

namespace Lychrel

variable {b : ℕ}

/-- Column structure of one addition: with `B = b^(len x - 1)`,
`R x = s + B * q x` for some `s < 2B`. -/
theorem R_split (hb : 1 < b) {x : ℕ} (hx : 0 < x) :
    ∃ s, s < 2 * b ^ (len b x - 1) ∧ R b x = s + b ^ (len b x - 1) * q b x := by
  obtain ⟨r, hr, hrev⟩ := rev_split hb hx
  set B := b ^ (len b x - 1) with hB
  have hBpos : 0 < B := by positivity
  have hm : x % B < B := Nat.mod_lt _ hBpos
  have hx' : x % B + B * lead b x = x := Nat.mod_add_div x B
  refine ⟨x % B + r, by omega, ?_⟩
  rw [R, hrev, q, mul_add]
  omega

theorem q_pos (hb : 1 < b) {x : ℕ} (hx : 0 < x) : 0 < q b x := by
  have := lead_pos hb hx
  unfold q
  omega

/-- The units digit of `R x` is `q x` modulo `b`. -/
theorem R_mod (hb : 1 < b) {x : ℕ} (hx : 0 < x) : R b x % b = q b x % b := by
  rw [R, Nat.add_mod, rev_mod hb hx, q, Nat.add_mod (x % b), Nat.mod_mod]

/-- **Doubling.** On a length-preserving addition, `q x ≤ b - 1` and `q (R x) ≥ 2 q x`. -/
theorem q_double (hb : 1 < b) {x : ℕ} (hx : 0 < x) (hN : len b (R b x) = len b x) :
    q b x < b ∧ 2 * q b x ≤ q b (R b x) := by
  obtain ⟨s, hs, hR⟩ := R_split hb hx
  have hl := len_pos (b := b) hx
  set B := b ^ (len b x - 1) with hB
  clear_value B
  have hBpos : 0 < B := by rw [hB]; positivity
  have hlt : R b x < b * B := by
    have h := lt_pow_len hb (R b x)
    rwa [hN, show len b x = len b x - 1 + 1 by omega, pow_succ', ← hB] at h
  obtain ⟨c, hcdef⟩ : ∃ c, s / B = c := ⟨_, rfl⟩
  have hdiv : R b x / B = c + q b x := by
    rw [hR, Nat.add_mul_div_left _ _ hBpos, hcdef]
  have hRb : R b x / B < b := (Nat.div_lt_iff_lt_mul hBpos).mpr (by linarith)
  have hsum : c + q b x < b := by rw [← hdiv]; exact hRb
  have hqb : q b x < b := by omega
  have hlead : lead b (R b x) = c + q b x := by
    rw [lead, hN, ← hB]; exact hdiv
  have hunit : R b x % b = q b x := by
    rw [R_mod hb hx, Nat.mod_eq_of_lt hqb]
  refine ⟨hqb, ?_⟩
  show 2 * q b x ≤ R b x % b + lead b (R b x)
  rw [hunit, hlead]
  omega

/-- On a digit gain the new leading digit is `1`. -/
theorem gain_lead (hb : 1 < b) {x : ℕ} (hx : 0 < x) (hG : len b (R b x) = len b x + 1) :
    lead b (R b x) = 1 := by
  have h1 := lt_pow_len hb x
  have h2 := rev_lt hb hx
  have h3 := pow_len_pred_le hb (R_pos (b := b) hx)
  rw [hG, Nat.add_sub_cancel] at h3
  have hBpos : 0 < b ^ len b x := by positivity
  have hlt : R b x / b ^ len b x < 2 :=
    (Nat.div_lt_iff_lt_mul hBpos).mpr (by rw [R]; omega)
  have hge : 1 ≤ R b x / b ^ len b x := (Nat.le_div_iff_mul_le hBpos).mpr (by omega)
  rw [lead, hG, Nat.add_sub_cancel]
  omega

/-- On a digit gain the new outer sum is `1 + (q x mod b)`. -/
theorem gain_q (hb : 1 < b) {x : ℕ} (hx : 0 < x) (hG : len b (R b x) = len b x + 1) :
    q b (R b x) = q b x % b + 1 := by
  show R b x % b + lead b (R b x) = _
  rw [R_mod hb hx, gain_lead hb hx hG]

/-- **Run bound.** Any `t` consecutive length-preserving additions satisfy
`t ≤ ⌈log₂ b⌉`, whatever the starting integer. In decimal, `t ≤ 4`. -/
theorem run_bound (hb : 1 < b) {y : ℕ} (hy : 0 < y) {t : ℕ}
    (hrun : ∀ i < t, len b ((R b)^[i + 1] y) = len b ((R b)^[i] y)) :
    t ≤ Nat.clog 2 b := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact Nat.zero_le _
  have key : ∀ i, i < t → 2 ^ i ≤ q b ((R b)^[i] y) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [pow_zero, Function.iterate_zero, id_eq]
      exact q_pos hb hy
    | succ i ih =>
      intro hi
      have hN := hrun i (by omega)
      rw [Function.iterate_succ_apply'] at hN ⊢
      have h1 := (q_double hb (R_iterate_pos hy i) hN).2
      have h2 := ih (by omega)
      rw [pow_succ]
      omega
  have hlast := hrun (t - 1) (by omega)
  rw [Function.iterate_succ_apply'] at hlast
  have hq := (q_double hb (R_iterate_pos hy (t - 1)) hlast).1
  have hk := key (t - 1) (by omega)
  have hpow : 2 ^ (t - 1) < b := by omega
  have := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr hpow
  omega

theorem len_iterate_mono (x : ℕ) {i k : ℕ} (h : i ≤ k) :
    len b ((R b)^[i] x) ≤ len b ((R b)^[k] x) := by
  induction k with
  | zero => rw [Nat.le_zero.mp h]
  | succ k ih =>
    rcases Nat.lt_or_ge i (k + 1) with hlt | hge
    · rw [Function.iterate_succ_apply']
      exact le_trans (ih (by omega)) (len_le_len_R _)
    · rw [show i = k + 1 by omega]

theorem last_gain_aux (hb : 1 < b) {x : ℕ} (hx : 0 < x) :
    ∀ k, len b x < len b ((R b)^[k] x) →
      ∃ j < k, len b ((R b)^[j] x) + 1 = len b ((R b)^[k] x) ∧
        ∀ i, j < i → i ≤ k → len b ((R b)^[i] x) = len b ((R b)^[k] x) := by
  intro k
  induction k with
  | zero => intro h; simp at h
  | succ k ih =>
    intro h
    have hmono : len b ((R b)^[k] x) ≤ len b ((R b)^[k + 1] x) := by
      rw [Function.iterate_succ_apply']; exact len_le_len_R _
    have hle : len b ((R b)^[k + 1] x) ≤ len b ((R b)^[k] x) + 1 := by
      rw [Function.iterate_succ_apply']; exact len_R_le hb (R_iterate_pos hx k)
    by_cases heq : len b ((R b)^[k] x) = len b ((R b)^[k + 1] x)
    · obtain ⟨j, hj, h1, h2⟩ := ih (by omega)
      refine ⟨j, by omega, by omega, fun i hi1 hi2 => ?_⟩
      rcases Nat.lt_or_ge i (k + 1) with hlt | hge
      · rw [h2 i hi1 (by omega), heq]
      · rw [show i = k + 1 by omega]
    · exact ⟨k, by omega, by omega, fun i hi1 hi2 => by rw [show i = k + 1 by omega]⟩

/-- **Theorem 3, orbit form.** If `R^[k] x` is longer than `x`, then for some `j` the
iterate `R^[j] x` has one digit fewer than `R^[k] x`, every later iterate up to step `k`
has the final length, and the number `t` of length-preserving additions after the gain
satisfies `t ≤ ⌈log₂ b⌉`. -/
theorem last_gain (hb : 1 < b) {x k : ℕ} (hx : 0 < x) (h : len b x < len b ((R b)^[k] x)) :
    ∃ j t, j + 1 + t = k ∧ len b ((R b)^[j] x) + 1 = len b ((R b)^[k] x) ∧
      t ≤ Nat.clog 2 b ∧
      ∀ i, j < i → i ≤ k → len b ((R b)^[i] x) = len b ((R b)^[k] x) := by
  obtain ⟨j, hj, h1, h2⟩ := last_gain_aux hb hx k h
  refine ⟨j, k - (j + 1), by omega, h1, ?_, h2⟩
  apply run_bound hb (R_iterate_pos hx (j + 1))
  intro i hi
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    h2 (i + 1 + (j + 1)) (by omega) (by omega), h2 (i + (j + 1)) (by omega) (by omega)]

/-- **Theorem 3.** An integer `y` is reachable from a shorter seed if and only if it is
reachable from a seed with exactly one digit fewer by a path `G N^t`: one gain followed
by `t ≤ ⌈log₂ b⌉` length-preserving additions. -/
theorem shorter_seed_iff (hb : 1 < b) (y : ℕ) :
    (∃ x k, len b x < len b y ∧ (R b)^[k] x = y) ↔
    (∃ z t, len b z + 1 = len b y ∧ t ≤ Nat.clog 2 b ∧ (R b)^[t + 1] z = y ∧
      ∀ i ≤ t, len b ((R b)^[i + 1] z) = len b y) := by
  constructor
  · rintro ⟨x, k, hlen, rfl⟩
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp at hlen
    obtain ⟨j, t, hk, h1, ht, h2⟩ := last_gain hb hx hlen
    refine ⟨(R b)^[j] x, t, h1, ht, ?_, fun i hi => ?_⟩
    · rw [← Function.iterate_add_apply, show t + 1 + j = k by omega]
    · rw [← Function.iterate_add_apply]
      exact h2 _ (by omega) (by omega)
  · rintro ⟨z, t, hz, -, hzy, -⟩
    exact ⟨z, t + 1, by omega, hzy⟩

/-- **Theorem 3, first visits.** The path `G N^t` can be taken as a suffix of the given
orbit, so if no term before `R^[k] x` is a palindrome, no term of that path before its
end is one either. -/
theorem shorter_seed_first_visit (hb : 1 < b) {x k : ℕ} (hx : 0 < x)
    (h : len b x < len b ((R b)^[k] x)) (hfv : ∀ i < k, ¬ IsPal b ((R b)^[i] x)) :
    ∃ z t, len b z + 1 = len b ((R b)^[k] x) ∧ t ≤ Nat.clog 2 b ∧
      (R b)^[t + 1] z = (R b)^[k] x ∧ ∀ i ≤ t, ¬ IsPal b ((R b)^[i] z) := by
  obtain ⟨j, t, hk, h1, ht, -⟩ := last_gain hb hx h
  refine ⟨(R b)^[j] x, t, h1, ht, ?_, fun i hi => ?_⟩
  · rw [← Function.iterate_add_apply, show t + 1 + j = k by omega]
  · rw [← Function.iterate_add_apply]
    exact hfv _ (by omega)

/-- In decimal, `⌈log₂ 10⌉ = 4`. -/
theorem clog_two_ten : Nat.clog 2 10 = 4 := by
  apply le_antisymm
  · exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
  · exact Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by norm_num))

/-- Five consecutive length-preserving decimal additions are impossible. -/
theorem decimal_run_le_four {y : ℕ} (hy : 0 < y) {t : ℕ}
    (hrun : ∀ i < t, len 10 ((R 10)^[i + 1] y) = len 10 ((R 10)^[i] y)) : t ≤ 4 :=
  clog_two_ten ▸ run_bound (by norm_num) hy hrun

end Lychrel
