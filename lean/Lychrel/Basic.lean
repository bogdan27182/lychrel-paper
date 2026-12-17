import Mathlib

/-!
# Reverse-and-add: definitions and digit facts

`rev b x` reverses the ordinary base-`b` digits of `x`, and `R b x = x + rev b x`.
Digits come from Mathlib's `Nat.digits`, which lists them from the units digit up
and has no leading zeros. The *outer sum* `q b x` is the units digit plus the
leading digit, as in the proof of Theorem 3 of the paper.
-/

namespace Lychrel

/-- Base-`b` digit reversal. -/
def rev (b x : ℕ) : ℕ := Nat.ofDigits b (Nat.digits b x).reverse

/-- Reverse-and-add, `R(x) = x + rev(x)`. -/
def R (b x : ℕ) : ℕ := x + rev b x

/-- The number of base-`b` digits of `x` (zero for `x = 0`). -/
def len (b x : ℕ) : ℕ := (Nat.digits b x).length

/-- `x` is a base-`b` palindrome. -/
def IsPal (b x : ℕ) : Prop := (Nat.digits b x).reverse = Nat.digits b x

/-- The leading base-`b` digit of `x`. -/
def lead (b x : ℕ) : ℕ := x / b ^ (len b x - 1)

/-- The outer sum: units digit plus leading digit. -/
def q (b x : ℕ) : ℕ := x % b + lead b x

variable {b : ℕ}

@[simp] theorem rev_zero : rev b 0 = 0 := by simp [rev]

@[simp] theorem R_zero : R b 0 = 0 := by simp [R]

@[simp] theorem R_iterate_zero (k : ℕ) : (R b)^[k] 0 = 0 :=
  Function.iterate_fixed R_zero k

theorem le_R (x : ℕ) : x ≤ R b x := Nat.le_add_right _ _

theorem len_pos {x : ℕ} (hx : 0 < x) : 0 < len b x := by
  unfold len
  exact List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne')

theorem lt_pow_len (hb : 1 < b) (x : ℕ) : x < b ^ len b x :=
  Nat.lt_base_pow_length_digits hb

theorem pow_len_pred_le (hb : 1 < b) {x : ℕ} (hx : 0 < x) : b ^ (len b x - 1) ≤ x := by
  have h := Nat.base_pow_length_digits_le b x hb hx.ne'
  have hl := len_pos (b := b) hx
  unfold len at hl ⊢
  have : b ^ (b.digits x).length = b * b ^ ((b.digits x).length - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [this] at h
  exact Nat.le_of_mul_le_mul_left h (by omega)

theorem len_mono {x y : ℕ} (h : x ≤ y) : len b x ≤ len b y :=
  Nat.le_length_digits_le b x y h

/-- The length is determined by the usual power bounds. -/
theorem len_eq_of_bounds (hb : 1 < b) {y d : ℕ} (hd : 0 < d)
    (h1 : b ^ (d - 1) ≤ y) (h2 : y < b ^ d) : len b y = d := by
  have hy : y ≠ 0 := by
    intro h0; subst h0
    exact absurd h1 (by have := Nat.one_le_pow (d - 1) b (by omega); omega)
  unfold len
  rw [Nat.length_digits b y hb hy]
  have : Nat.log b y = d - 1 := by
    rw [Nat.log_eq_iff (Or.inr ⟨hb, hy⟩)]
    exact ⟨h1, by rwa [show d - 1 + 1 = d by omega]⟩
  omega

theorem digits_lt (hb : 1 < b) (x : ℕ) : ∀ d ∈ Nat.digits b x, d < b :=
  fun _ hd => Nat.digits_lt_base hb hd

/-- Reversing the digits: the old units digit becomes the leading coefficient. -/
theorem rev_split (hb : 1 < b) {x : ℕ} (hx : 0 < x) :
    ∃ r, r < b ^ (len b x - 1) ∧ rev b x = r + b ^ (len b x - 1) * (x % b) := by
  have hd := Nat.digits_def' hb hx
  set l := Nat.digits b (x / b) with hl
  refine ⟨Nat.ofDigits b l.reverse, ?_, ?_⟩
  · have hlen : len b x - 1 = l.length := by simp [len, hd]
    rw [hlen, ← List.length_reverse]
    apply Nat.ofDigits_lt_base_pow_length hb
    intro d hdm
    exact Nat.digits_lt_base hb (List.mem_reverse.mp hdm)
  · have hlen : len b x - 1 = l.reverse.length := by simp [len, hd]
    rw [rev, hd, List.reverse_cons, Nat.ofDigits_append, hlen, Nat.ofDigits_singleton]

/-- `x` splits as its leading digit times `b^(len-1)` plus a remainder. -/
theorem lead_split (hb : 1 < b) {x : ℕ} (hx : 0 < x) :
    lead b x < b ∧ x % b ^ (len b x - 1) + b ^ (len b x - 1) * lead b x = x := by
  have hpos : 0 < b ^ (len b x - 1) := Nat.pos_of_ne_zero (by positivity)
  refine ⟨?_, by rw [lead, Nat.mod_add_div]⟩
  rw [lead, Nat.div_lt_iff_lt_mul hpos, ← pow_succ']
  rw [show len b x - 1 + 1 = len b x by have := len_pos (b := b) hx; omega]
  exact lt_pow_len hb x

theorem lead_pos (hb : 1 < b) {x : ℕ} (hx : 0 < x) : 0 < lead b x := by
  unfold lead
  exact Nat.div_pos (pow_len_pred_le hb hx) (by positivity)

/-- The units digit of `rev x` is the leading digit of `x`. -/
theorem rev_mod (hb : 1 < b) {x : ℕ} (hx : 0 < x) : rev b x % b = lead b x := by
  have hne : Nat.digits b x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  set l := Nat.digits b x with hl
  have hsplit := List.dropLast_append_getLast hne
  set a := l.getLast hne
  have ha : a < b := Nat.digits_lt_base hb (List.getLast_mem hne)
  have hlen : l.dropLast.length = len b x - 1 := by simp [len, ← hl]
  have hlow : Nat.ofDigits b l.dropLast < b ^ (len b x - 1) := by
    rw [← hlen]
    apply Nat.ofDigits_lt_base_pow_length hb
    intro d hdm
    exact Nat.digits_lt_base hb (List.mem_of_mem_dropLast hdm)
  have hx' : x = Nat.ofDigits b l.dropLast + b ^ (len b x - 1) * a := by
    conv_lhs => rw [← Nat.ofDigits_digits b x, ← hl, ← hsplit]
    rw [Nat.ofDigits_append, Nat.ofDigits_singleton, hlen]
  have hlead : lead b x = a := by
    show x / b ^ (len b x - 1) = a
    set B := b ^ (len b x - 1) with hB
    have hpos : 0 < B := Nat.pos_of_ne_zero (by positivity)
    rw [hx', mul_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlow, zero_add]
  have hrev : rev b x = a + b * Nat.ofDigits b l.dropLast.reverse := by
    rw [rev, ← hl]
    conv_lhs => rw [← hsplit]
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      Nat.ofDigits_cons]
  rw [hrev, hlead, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem rev_lt (hb : 1 < b) {x : ℕ} (hx : 0 < x) : rev b x < b ^ len b x := by
  obtain ⟨r, hr, hrev⟩ := rev_split hb hx
  have hu : x % b < b := Nat.mod_lt _ (by omega)
  have hl := len_pos (b := b) hx
  rw [hrev]
  calc r + b ^ (len b x - 1) * (x % b) < b ^ (len b x - 1) * (x % b + 1) := by
        rw [mul_add, mul_one]; omega
    _ ≤ b ^ (len b x - 1) * b := Nat.mul_le_mul_left _ hu
    _ = b ^ len b x := by rw [← pow_succ]; congr 1; omega

theorem R_pos {x : ℕ} (hx : 0 < x) : 0 < R b x := lt_of_lt_of_le hx (le_R x)

theorem R_iterate_pos {x : ℕ} (hx : 0 < x) (k : ℕ) : 0 < (R b)^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact R_pos ih

/-- One addition gains at most one digit. -/
theorem len_R_le (hb : 1 < b) {x : ℕ} (hx : 0 < x) : len b (R b x) ≤ len b x + 1 := by
  have h1 := lt_pow_len hb x
  have h2 := rev_lt hb hx
  have hlt : R b x < b ^ (len b x + 1) := by
    rw [R, pow_succ]
    calc x + rev b x < b ^ len b x + b ^ len b x := by omega
      _ = b ^ len b x * 2 := by ring
      _ ≤ b ^ len b x * b := Nat.mul_le_mul_left _ hb
  by_contra hc
  push Not at hc
  have := pow_len_pred_le hb (R_pos (b := b) hx)
  have : b ^ (len b x + 1) ≤ b ^ (len b (R b x) - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem len_le_len_R (x : ℕ) : len b x ≤ len b (R b x) := len_mono (le_R x)

end Lychrel
