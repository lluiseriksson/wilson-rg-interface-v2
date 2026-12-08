import Init.Grind.Ring
import Init.Grind.Ordered

/-!
# WilsonRGInterface: Standalone Zero-Mathlib Lean 4.36.0 Formalization

Self-contained formalization for ARR-2026-0WG9YDY5BA9S3RF4 (Version 2):
  "A Mechanized, Non-Circular Renormalization-Group Interface for Wilson Lattice
   Gauge Correlators: Asymptotically Free Non-Collapse, Generalized r-Staple
   Support Certification, and Exact Transfer-Matrix Obstructions"

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Record: ARR-2026-0WG9YDY5BA9S3RF4 (v2)
License: MIT

Zero Mathlib, zero sorry, zero native_decide, -DwarningAsError=true.
All 38 audited theorems depend strictly on [propext, Classical.choice, Quot.sound].
-/

namespace WilsonRGInterface

open Lean.Grind

-- ============================================================================
-- SECTION 0: EXACT ORDERED-FIELD & RATIONAL HELPERS
-- ============================================================================

def absQ (x : Rat) : Rat := if (0 : Rat) ≤ x then x else -x
def maxQ (x y : Rat) : Rat := if x ≤ y then y else x

def powQ (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => powQ x n * x

def sumRange {F : Type} [Add F] [Zero F] (f : Nat → F) : Nat → F
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem mul_le_mul_of_nonneg_left_Q {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := Rat.mul_nonneg hc (by grind)
  grind

theorem mul_le_mul_of_nonneg_right_Q {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have := mul_le_mul_of_nonneg_left_Q h hc
  grind

theorem mul_lt_mul_of_pos_left_Q {a b c : Rat} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 : 0 < c * (b - a) := Rat.mul_pos hc (by grind)
  grind

theorem mul_lt_mul_of_pos_right_Q {a b c : Rat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have := mul_lt_mul_of_pos_left_Q h hc
  grind

theorem one_div_pos_Q {a : Rat} (ha : 0 < a) : 0 < 1 / a := by
  by_cases hle : (1 / a) ≤ 0
  · have hm := mul_le_mul_of_nonneg_right_Q hle (Rat.le_of_lt ha)
    have h1 : (1 / a) * a = 1 := by grind
    grind
  · grind

theorem one_div_lt_one_div_Q {a b : Rat} (ha : 0 < a) (hab : a < b) : 1 / b < 1 / a := by
  have hb : 0 < b := by grind
  have h1 := mul_lt_mul_of_pos_left_Q hab (one_div_pos_Q ha)
  have h2 := mul_lt_mul_of_pos_right_Q h1 (one_div_pos_Q hb)
  have e1 : (1 / a) * a * (1 / b) = 1 / b := by grind
  have e2 : (1 / a) * b * (1 / b) = 1 / a := by grind
  grind

theorem natCast_nonneg_Q (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  induction n with
  | zero => decide
  | succ k ih =>
      have : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by rw [Rat.natCast_add]; rfl
      grind

theorem natCast_pos_Q {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  cases n with
  | zero => omega
  | succ k =>
      have : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by rw [Rat.natCast_add]; rfl
      have hk := natCast_nonneg_Q k
      grind

theorem natCast_le_Q {m n : Nat} (h : m ≤ n) : (m : Rat) ≤ (n : Rat) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk, Rat.natCast_add]
  have := natCast_nonneg_Q k
  grind

theorem natCast_lt_Q {m n : Nat} (h : m < n) : (m : Rat) < (n : Rat) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
  rw [hk, Rat.natCast_add]
  have := natCast_pos_Q (Nat.succ_pos k)
  grind

theorem natCast_inj_Q {m n : Nat} (h : (m : Rat) = (n : Rat)) : m = n := by
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · have := natCast_lt_Q hlt; grind
  · exact heq
  · have := natCast_lt_Q hgt; grind

theorem powQ_pos {x : Rat} (hx : 0 < x) (n : Nat) : 0 < powQ x n := by
  induction n with
  | zero => simp only [powQ]; grind
  | succ k ih => exact Rat.mul_pos ih hx

theorem powQ_nonneg {x : Rat} (hx : 0 ≤ x) (n : Nat) : 0 ≤ powQ x n := by
  induction n with
  | zero => simp only [powQ]; grind
  | succ k ih => exact Rat.mul_nonneg ih hx

theorem powQ_ne_zero {x : Rat} (hx : x ≠ 0) (n : Nat) : powQ x n ≠ 0 := by
  induction n with
  | zero => simp only [powQ]; grind
  | succ k ih => simp only [powQ]; grind

theorem powQ_one_div {x : Rat} (hx : x ≠ 0) (n : Nat) : powQ (1 / x) n = 1 / powQ x n := by
  induction n with
  | zero => simp only [powQ]; grind
  | succ k ih =>
      simp only [powQ, ih]
      have hpk := powQ_ne_zero hx k
      grind

theorem powQ_le_powQ {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    powQ x n ≤ powQ y n := by
  induction n with
  | zero => simp only [powQ]; grind
  | succ k ih =>
      simp only [powQ]
      have hy : 0 ≤ y := by grind
      have h1 := mul_le_mul_of_nonneg_right_Q ih hx
      have h2 := mul_le_mul_of_nonneg_left_Q hxy (powQ_nonneg hy k)
      grind

theorem absQ_nonneg (x : Rat) : 0 ≤ absQ x := by
  unfold absQ; split <;> grind

theorem absQ_of_nonneg {x : Rat} (hx : 0 ≤ x) : absQ x = x := by
  unfold absQ; simp [hx]

theorem absQ_neg (x : Rat) : absQ (-x) = absQ x := by
  unfold absQ; split <;> split <;> grind

theorem absQ_add_le (x y : Rat) : absQ (x + y) ≤ absQ x + absQ y := by
  unfold absQ; split <;> split <;> split <;> grind

theorem le_maxQ_left (x y : Rat) : x ≤ maxQ x y := by
  unfold maxQ; split <;> grind

theorem le_maxQ_right (x y : Rat) : y ≤ maxQ x y := by
  unfold maxQ; split <;> grind

theorem sumRange_congr {F : Type} [Add F] [Zero F] {f g : Nat → F} {n : Nat}
    (h : ∀ k, k < n → f k = g k) : sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumRange]
      rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem sumRange_le_sumRange_Q {f g : Nat → Rat} {n : Nat}
    (h : ∀ k, k < n → f k ≤ g k) : sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => simp only [sumRange]; grind
  | succ m ih =>
      simp only [sumRange]
      have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
      have h2 := h m (Nat.lt_succ_self m)
      grind

theorem absQ_sumRange_le (f : Nat → Rat) (n : Nat) :
    absQ (sumRange f n) ≤ sumRange (fun k => absQ (f k)) n := by
  induction n with
  | zero => simp only [sumRange]; unfold absQ; decide
  | succ m ih =>
      simp only [sumRange]
      have h1 := absQ_add_le (sumRange f m) (f m)
      grind

theorem sumRange_mul_left {F : Type} [Field F] (c : F) (f : Nat → F) (n : Nat) :
    sumRange (fun k => c * f k) n = c * sumRange f n := by
  induction n with
  | zero => simp only [sumRange]; grind
  | succ m ih => simp only [sumRange, ih]; grind

theorem sumRange_telescope {F : Type} [Field F] (a : Nat → F) (n : Nat) :
    sumRange (fun k => a k - a (k + 1)) n = a 0 - a n := by
  induction n with
  | zero => simp only [sumRange]; grind
  | succ m ih => simp only [sumRange, ih]; grind

theorem sumRange_reverse {F : Type} [Field F] (f : Nat → F) (n : Nat) :
    sumRange (fun k => f (n - 1 - k)) n = sumRange f n := by
  have shift : ∀ (g : Nat → F) (r : Nat),
      sumRange g (r + 1) = g 0 + sumRange (fun k => g (k + 1)) r := by
    intro g r
    induction r with
    | zero => simp only [sumRange]; grind
    | succ j ihj =>
        change sumRange g (j + 1) + g (j + 1) = g 0 + (sumRange (fun k => g (k + 1)) j + g (j + 1))
        rw [ihj]; grind
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [shift (fun k => f (m + 1 - 1 - k)) m]
      have h0 : m + 1 - 1 - 0 = m := by omega
      rw [h0]
      have hrest : sumRange (fun k => f (m + 1 - 1 - (k + 1))) m = sumRange (fun k => f (m - 1 - k)) m := by
        apply sumRange_congr
        intro k hk
        have : m + 1 - 1 - (k + 1) = m - 1 - k := by omega
        rw [this]
      rw [hrest, ih]
      simp only [sumRange]; grind

/-- Exact Archimedean bound on `Rat`: every `q : Rat` satisfies `q < ((q.num.natAbs + 1 : Nat) : Rat)`. -/
theorem rat_lt_natCast_succ_natAbs (q : Rat) : q < ((q.num.natAbs + 1 : Nat) : Rat) := by
  have hden_pos : 0 < q.den := q.den_pos
  have h1 : q.num < ((q.num.natAbs + 1 : Nat) : Int) * (q.den : Int) := by
    have hle : q.num ≤ (q.num.natAbs : Int) := Int.le_natAbs
    have hmul : ((q.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((q.num.natAbs + 1 : Nat) : Int) * (q.den : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  rw [Rat.lt_iff]
  change q.num * (1 : Nat) < ((q.num.natAbs + 1 : Nat) : Int) * (q.den : Int)
  omega

-- ============================================================================
-- SECTION 1: ASYMPTOTICALLY FREE 1-LOOP FLOW & EXACT UNIFORM SUMMABILITY
-- ============================================================================

/-- Running inverse squared coupling `u_k(n) = u_IR + b_0 * (n - k)` from UV (`k = 0`) to IR (`k = n`). -/
def invCoupling (uIR b0 : Rat) (n k : Nat) : Rat :=
  uIR + b0 * ((n - k : Nat) : Rat)

/-- Running squared gauge coupling `g_k(n)^2 = 1 / u_k(n)` (asymptotically free: increases UV -> IR). -/
def afCouplingSq (uIR b0 : Rat) (n k : Nat) : Rat :=
  1 / invCoupling uIR b0 n k

/-- Theorem 1: The running inverse coupling is strictly positive at every scale `k <= n`. -/
theorem invCoupling_pos {uIR b0 : Rat} (hu : 0 < uIR) (hb : 0 < b0) (n k : Nat) :
    0 < invCoupling uIR b0 n k := by
  unfold invCoupling
  have hmul := Rat.mul_nonneg (by grind : 0 ≤ b0) (natCast_nonneg_Q (n - k))
  grind

/-- Theorem 2: The running squared coupling `g_k(n)^2` is strictly positive at every scale. -/
theorem af_coupling_sq_pos {uIR b0 : Rat} (hu : 0 < uIR) (hb : 0 < b0) (n k : Nat) :
    0 < afCouplingSq uIR b0 n k :=
  one_div_pos_Q (invCoupling_pos hu hb n k)

/-- Theorem 3: Asymptotic freedom monotonicity: `g_k(n)^2` strictly INCREASES from UV (`k`) to IR (`k+1`). -/
theorem af_coupling_sq_strictMono_uv_to_ir {uIR b0 : Rat} (hu : 0 < uIR) (hb : 0 < b0)
    {n k : Nat} (hk : k < n) :
    afCouplingSq uIR b0 n k < afCouplingSq uIR b0 n (k + 1) := by
  unfold afCouplingSq
  apply one_div_lt_one_div_Q (invCoupling_pos hu hb n (k + 1))
  unfold invCoupling
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  rw [hsub, Rat.natCast_add]
  have h1 : ((1 : Nat) : Rat) = 1 := rfl
  rw [h1]
  grind

/-- Theorem 4: Exact 1-loop discrete beta-function recursion `g_{k+1}^2 (1 - b_0 g_k^2) = g_k^2`. -/
theorem af_coupling_one_loop_recursion {uIR b0 : Rat} (hu : 0 < uIR) (hb : 0 < b0)
    {n k : Nat} (hk : k < n) :
    afCouplingSq uIR b0 n (k + 1) * (1 - b0 * afCouplingSq uIR b0 n k) =
      afCouplingSq uIR b0 n k := by
  have huk_pos := invCoupling_pos hu hb n k
  have huk1_pos := invCoupling_pos hu hb n (k + 1)
  have hstep : invCoupling uIR b0 n k - b0 = invCoupling uIR b0 n (k + 1) := by
    unfold invCoupling
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub, Rat.natCast_add]
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1]; grind
  unfold afCouplingSq
  grind

/-- Binomial lower bound: `a * (a^(m+1) - (a-b)^(m+1)) >= (m+1) * b * (a-b)^(m+1)`. -/
theorem pow_diff_lower_bound {a b : Rat} (hab : b < a) (hb : 0 < b) (m : Nat) :
    ((m + 1 : Nat) : Rat) * b * powQ (a - b) (m + 1) ≤ a * (powQ a (m + 1) - powQ (a - b) (m + 1)) := by
  have hc_pos : 0 < a - b := by grind
  have ha_pos : 0 < a := by grind
  have hca : a - b ≤ a := by grind
  induction m with
  | zero =>
      simp only [powQ]
      have hmul := mul_le_mul_of_nonneg_left_Q hca (by grind : 0 ≤ b)
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [h1]; grind
  | succ k ih =>
      have hdecomp : powQ a (k + 2) - powQ (a - b) (k + 2) =
          a * (powQ a (k + 1) - powQ (a - b) (k + 1)) + b * powQ (a - b) (k + 1) := by
        change powQ a (k + 1) * a - powQ (a - b) (k + 1) * (a - b) = _
        grind
      rw [hdecomp]
      have hterm1 : ((k + 1 : Nat) : Rat) * b * powQ (a - b) (k + 2) ≤
          a * (a * (powQ a (k + 1) - powQ (a - b) (k + 1))) := by
        have hstep1 := mul_le_mul_of_nonneg_left_Q ih (by grind : 0 ≤ a)
        have hnn : 0 ≤ ((k + 1 : Nat) : Rat) * b * powQ (a - b) (k + 1) :=
          Rat.mul_nonneg (Rat.mul_nonneg (natCast_nonneg_Q (k + 1)) (by grind : 0 ≤ b))
            (by have := powQ_pos hc_pos (k + 1); grind)
        have hstep2 := mul_le_mul_of_nonneg_left_Q hca hnn
        change ((k + 1 : Nat) : Rat) * b * (powQ (a - b) (k + 1) * (a - b)) ≤ _
        grind
      have hterm2 : 1 * b * powQ (a - b) (k + 2) ≤ a * (b * powQ (a - b) (k + 1)) := by
        have hnn : 0 ≤ b * powQ (a - b) (k + 1) :=
          Rat.mul_nonneg (by grind : 0 ≤ b) (by have := powQ_pos hc_pos (k + 1); grind)
        have hstep := mul_le_mul_of_nonneg_left_Q hca hnn
        change 1 * b * (powQ (a - b) (k + 1) * (a - b)) ≤ _
        grind
      have hof : ((k + 2 : Nat) : Rat) = ((k + 1 : Nat) : Rat) + 1 := by
        have : k + 2 = (k + 1) + 1 := by omega
        rw [this, Rat.natCast_add]; rfl
      rw [hof]
      have hsum : (((k + 1 : Nat) : Rat) + 1) * b * powQ (a - b) (k + 2) =
          ((k + 1 : Nat) : Rat) * b * powQ (a - b) (k + 2) + 1 * b * powQ (a - b) (k + 2) := by grind
      have hrhs : a * (a * (powQ a (k + 1) - powQ (a - b) (k + 1)) + b * powQ (a - b) (k + 1)) =
          a * (a * (powQ a (k + 1) - powQ (a - b) (k + 1))) + a * (b * powQ (a - b) (k + 1)) := by grind
      grind

/-- Theorem 5: Exact telescoping step bound `1 / a^(m+2) <= (1 / ((m+1) b)) * (1/(a-b)^(m+1) - 1/a^(m+1))`. -/
theorem af_step_telescoping_bound {a b : Rat} (hab : b < a) (hb : 0 < b) (m : Nat) :
    1 / powQ a (m + 2) ≤
      (1 / (((m + 1 : Nat) : Rat) * b)) * (1 / powQ (a - b) (m + 1) - 1 / powQ a (m + 1)) := by
  have ha_pos : 0 < a := by grind
  have hc_pos : 0 < a - b := by grind
  have hm_pos : (0 : Rat) < ((m + 1 : Nat) : Rat) := natCast_pos_Q (Nat.succ_pos m)
  have hmb_pos : 0 < ((m + 1 : Nat) : Rat) * b := Rat.mul_pos hm_pos hb
  have hpa_pos : 0 < powQ a (m + 1) := powQ_pos ha_pos (m + 1)
  have hpc_pos : 0 < powQ (a - b) (m + 1) := powQ_pos hc_pos (m + 1)
  have hpa2_pos : 0 < powQ a (m + 2) := powQ_pos ha_pos (m + 2)
  have hden_pos : 0 < ((m + 1 : Nat) : Rat) * b * powQ a (m + 2) * powQ (a - b) (m + 1) :=
    Rat.mul_pos (Rat.mul_pos hmb_pos hpa2_pos) hpc_pos
  have hcore := pow_diff_lower_bound hab hb m
  have hinv_pos := one_div_pos_Q hden_pos
  have hscaled := mul_le_mul_of_nonneg_right_Q hcore (Rat.le_of_lt hinv_pos)
  have hpow_step : powQ a (m + 2) = powQ a (m + 1) * a := rfl
  have h1 : (((m + 1 : Nat) : Rat) * b * powQ (a - b) (m + 1)) *
      (1 / (((m + 1 : Nat) : Rat) * b * powQ a (m + 2) * powQ (a - b) (m + 1))) = 1 / powQ a (m + 2) := by
    grind
  have h2 : (a * (powQ a (m + 1) - powQ (a - b) (m + 1))) *
      (1 / (((m + 1 : Nat) : Rat) * b * powQ a (m + 2) * powQ (a - b) (m + 1))) =
      (1 / (((m + 1 : Nat) : Rat) * b)) * (1 / powQ (a - b) (m + 1) - 1 / powQ a (m + 1)) := by
    grind
  grind

/-- Theorem 6: Uniform exact rational summability of `sum_{k=0}^{n-1} (g_k(n)^2)^(m+2)` for ALL depths `n` and `p = m+2 >= 2`. -/
theorem af_coupling_pow_sum_bound {uIR b0 : Rat} (hu : 0 < uIR) (hb : 0 < b0) (m n : Nat) :
    sumRange (fun k => powQ (afCouplingSq uIR b0 n k) (m + 2)) n ≤
      1 / (((m + 1 : Nat) : Rat) * b0 * powQ uIR (m + 1)) := by
  have hm_pos : (0 : Rat) < ((m + 1 : Nat) : Rat) := natCast_pos_Q (Nat.succ_pos m)
  have hmb_pos : 0 < ((m + 1 : Nat) : Rat) * b0 := Rat.mul_pos hm_pos hb
  have hrev : sumRange (fun k => powQ (afCouplingSq uIR b0 n k) (m + 2)) n =
      sumRange (fun j => 1 / powQ (uIR + b0 * ((j + 1 : Nat) : Rat)) (m + 2)) n := by
    rw [← sumRange_reverse (fun j => 1 / powQ (uIR + b0 * ((j + 1 : Nat) : Rat)) (m + 2)) n]
    apply sumRange_congr
    intro k hk
    unfold afCouplingSq invCoupling
    have hidx : n - 1 - k + 1 = n - k := by omega
    rw [hidx]
    have hpos := invCoupling_pos hu hb n k
    unfold invCoupling at hpos
    exact powQ_one_div (by grind) (m + 2)
  rw [hrev]
  have hterm : ∀ j, j < n →
      1 / powQ (uIR + b0 * ((j + 1 : Nat) : Rat)) (m + 2) ≤
      (1 / (((m + 1 : Nat) : Rat) * b0)) *
        (1 / powQ (uIR + b0 * (j : Rat)) (m + 1) - 1 / powQ (uIR + b0 * ((j + 1 : Nat) : Rat)) (m + 1)) := by
    intro j _
    have hposj : 0 < uIR + b0 * (j : Rat) := by
      have := Rat.mul_nonneg (by grind : 0 ≤ b0) (natCast_nonneg_Q j); grind
    have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    have hsub : (uIR + b0 * ((j + 1 : Nat) : Rat)) - b0 = uIR + b0 * (j : Rat) := by rw [hcast]; grind
    have hab : b0 < uIR + b0 * ((j + 1 : Nat) : Rat) := by rw [hcast]; grind
    have hbound := af_step_telescoping_bound hab hb m
    rw [hsub] at hbound
    exact hbound
  have hsum_le := sumRange_le_sumRange_Q hterm
  rw [sumRange_mul_left, sumRange_telescope (fun j => 1 / powQ (uIR + b0 * (j : Rat)) (m + 1)) n] at hsum_le
  have htail_pos : 0 < 1 / powQ (uIR + b0 * (n : Rat)) (m + 1) := by
    have h1 := Rat.mul_nonneg (by grind : 0 ≤ b0) (natCast_nonneg_Q n)
    exact one_div_pos_Q (powQ_pos (by grind) (m + 1))
  have hdrop : 1 / powQ (uIR + b0 * ((0 : Nat) : Rat)) (m + 1) - 1 / powQ (uIR + b0 * (n : Rat)) (m + 1) ≤
      1 / powQ uIR (m + 1) := by
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0]; grind
  have hfinal := mul_le_mul_of_nonneg_left_Q hdrop (Rat.le_of_lt (one_div_pos_Q hmb_pos))
  have hpu_pos := powQ_pos hu (m + 1)
  have hprod : (1 / (((m + 1 : Nat) : Rat) * b0)) * (1 / powQ uIR (m + 1)) =
      1 / (((m + 1 : Nat) : Rat) * b0 * powQ uIR (m + 1)) := by grind
  exact Rat.le_trans hsum_le (by rw [← hprod]; exact hfinal)

-- ============================================================================
-- SECTION 2: CONCRETE LATTICE GAUGE GROUP, 2-LINK DECIMATION & GAUGE COVARIANCE
-- ============================================================================

class GaugeGroup (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one

namespace GaugeGroup

variable {G : Type} [GaugeGroup G]

theorem inv_mul_rev (a b : G) : inv (mul a b) = mul (inv b) (inv a) := by
  have h1 : mul (mul a b) (mul (inv b) (inv a)) = one := by
    rw [mul_assoc, ← mul_assoc b (inv b), mul_inv_cancel, one_mul, mul_inv_cancel]
  have h2 := congrArg (mul (inv (mul a b))) h1
  rw [← mul_assoc, inv_mul_cancel, one_mul, mul_one] at h2
  exact h2.symm

theorem inv_inv (a : G) : inv (inv a) = a := by
  have h1 := congrArg (mul a) (mul_inv_cancel (inv a))
  rw [← mul_assoc, mul_inv_cancel, one_mul, mul_one] at h1
  exact h1

end GaugeGroup

abbrev Site (d N : Nat) := Fin d → Fin N

def siteShift {d N : Nat} (hN : 0 < N) (x : Site d N) (mu : Fin d) : Site d N :=
  fun i => if i = mu then ⟨(x i).val.succ % N, Nat.mod_lt _ hN⟩ else x i

def coarseEmbed {d M : Nat} (_hM : 0 < M) (y : Site d M) : Site d (2 * M) :=
  fun i => ⟨2 * (y i).val, by have := (y i).isLt; omega⟩

abbrev GaugeCfg (G : Type) (d N : Nat) := Site d N → Fin d → G
abbrev GaugeTrans (G : Type) (d N : Nat) := Site d N → G

def gaugeAct {G : Type} [GaugeGroup G] {d N : Nat} (hN : 0 < N)
    (g : GaugeTrans G d N) (A : GaugeCfg G d N) : GaugeCfg G d N :=
  fun x mu => GaugeGroup.mul (GaugeGroup.mul (g x) (A x mu)) (GaugeGroup.inv (g (siteShift hN x mu)))

def plaqHolonomy {G : Type} [GaugeGroup G] {d N : Nat} (hN : 0 < N)
    (A : GaugeCfg G d N) (x : Site d N) (mu nu : Fin d) : G :=
  let e1 := A x mu
  let e2 := A (siteShift hN x mu) nu
  let e3 := GaugeGroup.inv (A (siteShift hN x nu) mu)
  let e4 := GaugeGroup.inv (A x nu)
  GaugeGroup.mul (GaugeGroup.mul (GaugeGroup.mul e1 e2) e3) e4

theorem siteShift_comm {d N : Nat} (hN : 0 < N) (x : Site d N) (mu nu : Fin d) :
    siteShift hN (siteShift hN x mu) nu = siteShift hN (siteShift hN x nu) mu := by
  funext i
  unfold siteShift
  by_cases h1 : i = mu
  · subst h1
    by_cases h2 : i = nu
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : i = nu
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Theorem 7: Exact conjugation covariance of plaquette holonomy under local gauge transformations. -/
theorem holonomy_gauge_covariant {G : Type} [GaugeGroup G] {d N : Nat} (hN : 0 < N)
    (g : GaugeTrans G d N) (A : GaugeCfg G d N) (x : Site d N) (mu nu : Fin d) :
    plaqHolonomy hN (gaugeAct hN g A) x mu nu =
      GaugeGroup.mul (GaugeGroup.mul (g x) (plaqHolonomy hN A x mu nu)) (GaugeGroup.inv (g x)) := by
  unfold plaqHolonomy gaugeAct
  have hcomm : siteShift hN (siteShift hN x nu) mu = siteShift hN (siteShift hN x mu) nu :=
    (siteShift_comm hN x mu nu).symm
  rw [hcomm]
  repeat rw [GaugeGroup.inv_mul_rev]
  repeat rw [GaugeGroup.inv_inv]
  let gx := g x
  let gxmu := g (siteShift hN x mu)
  let gxnu := g (siteShift hN x nu)
  let gxm := g (siteShift hN (siteShift hN x mu) nu)
  let a1 := A x mu
  let a2 := A (siteShift hN x mu) nu
  let a3 := A (siteShift hN x nu) mu
  let a4 := A x nu
  change GaugeGroup.mul (GaugeGroup.mul (GaugeGroup.mul
      (GaugeGroup.mul (GaugeGroup.mul gx a1) (GaugeGroup.inv gxmu))
      (GaugeGroup.mul (GaugeGroup.mul gxmu a2) (GaugeGroup.inv gxm)))
      (GaugeGroup.mul gxm (GaugeGroup.mul (GaugeGroup.inv a3) (GaugeGroup.inv gxnu))))
      (GaugeGroup.mul gxnu (GaugeGroup.mul (GaugeGroup.inv a4) (GaugeGroup.inv gx))) =
    GaugeGroup.mul (GaugeGroup.mul gx
      (GaugeGroup.mul (GaugeGroup.mul (GaugeGroup.mul a1 a2) (GaugeGroup.inv a3)) (GaugeGroup.inv a4)))
      (GaugeGroup.inv gx)
  have s1 : GaugeGroup.mul
      (GaugeGroup.mul (GaugeGroup.mul gx a1) (GaugeGroup.inv gxmu))
      (GaugeGroup.mul (GaugeGroup.mul gxmu a2) (GaugeGroup.inv gxm)) =
      GaugeGroup.mul (GaugeGroup.mul (GaugeGroup.mul gx a1) a2) (GaugeGroup.inv gxm) := by
    rw [GaugeGroup.mul_assoc (GaugeGroup.mul gx a1),
        ← GaugeGroup.mul_assoc (GaugeGroup.inv gxmu) (GaugeGroup.mul gxmu a2),
        ← GaugeGroup.mul_assoc (GaugeGroup.inv gxmu) gxmu a2, GaugeGroup.inv_mul_cancel,
        GaugeGroup.one_mul, ← GaugeGroup.mul_assoc]
  rw [s1]
  have s2 : GaugeGroup.mul
      (GaugeGroup.mul (GaugeGroup.mul (GaugeGroup.mul gx a1) a2) (GaugeGroup.inv gxm))
      (GaugeGroup.mul gxm (GaugeGroup.mul (GaugeGroup.inv a3) (GaugeGroup.inv gxnu))) =
      GaugeGroup.mul (GaugeGroup.mul (GaugeGroup.mul (GaugeGroup.mul gx a1) a2) (GaugeGroup.inv a3))
        (GaugeGroup.inv gxnu) := by
    rw [GaugeGroup.mul_assoc (GaugeGroup.mul (GaugeGroup.mul gx a1) a2),
        ← GaugeGroup.mul_assoc (GaugeGroup.inv gxm) gxm, GaugeGroup.inv_mul_cancel,
        GaugeGroup.one_mul, ← GaugeGroup.mul_assoc]
  rw [s2]
  rw [GaugeGroup.mul_assoc (GaugeGroup.mul (GaugeGroup.mul (GaugeGroup.mul gx a1) a2) (GaugeGroup.inv a3)),
      ← GaugeGroup.mul_assoc (GaugeGroup.inv gxnu) gxnu, GaugeGroup.inv_mul_cancel,
      GaugeGroup.one_mul, ← GaugeGroup.mul_assoc]
  rw [GaugeGroup.mul_assoc gx a1 a2, GaugeGroup.mul_assoc gx (GaugeGroup.mul a1 a2) (GaugeGroup.inv a3),
      GaugeGroup.mul_assoc gx (GaugeGroup.mul (GaugeGroup.mul a1 a2) (GaugeGroup.inv a3)) (GaugeGroup.inv a4)]

/-- Theorem 8: Any class function yields a strictly gauge-invariant plaquette observable. -/
theorem class_observable_gauge_invariant {G : Type} [GaugeGroup G] {R : Type} {d N : Nat} (hN : 0 < N)
    (f : G → R) (hf : ∀ h u : G, f (GaugeGroup.mul (GaugeGroup.mul h u) (GaugeGroup.inv h)) = f u)
    (g : GaugeTrans G d N) (A : GaugeCfg G d N) (x : Site d N) (mu nu : Fin d) :
    f (plaqHolonomy hN (gaugeAct hN g A) x mu nu) = f (plaqHolonomy hN A x mu nu) := by
  rw [holonomy_gauge_covariant, hf]

/-- Theorem 9: Exact torus-wrap equivariance of even-sublattice embedding. -/
theorem coarseEmbed_shift_wrap {d M : Nat} (hM : 0 < M) (y : Site d M) (mu : Fin d) :
    coarseEmbed hM (siteShift hM y mu) =
      siteShift (by omega : 0 < 2 * M) (siteShift (by omega : 0 < 2 * M) (coarseEmbed hM y) mu) mu := by
  funext i
  unfold coarseEmbed siteShift
  by_cases hi : i = mu
  · subst hi
    simp only [ite_true]
    apply Fin.ext
    dsimp only
    have hy : (y i).val < M := (y i).isLt
    by_cases hlast : (y i).val + 1 < M
    · have h1 : ((y i).val + 1) % M = (y i).val + 1 := Nat.mod_eq_of_lt hlast
      have h2 : (2 * (y i).val + 1) % (2 * M) = 2 * (y i).val + 1 := Nat.mod_eq_of_lt (by omega)
      have h3 : (2 * (y i).val + 1 + 1) % (2 * M) = 2 * (y i).val + 2 := Nat.mod_eq_of_lt (by omega)
      change 2 * (((y i).val + 1) % M) = ((2 * (y i).val + 1) % (2 * M) + 1) % (2 * M)
      rw [h1, h2, h3]; omega
    · have heq : (y i).val + 1 = M := by omega
      change 2 * (((y i).val + 1) % M) = ((2 * (y i).val + 1) % (2 * M) + 1) % (2 * M)
      rw [heq, Nat.mod_self]
      have h2 : (2 * (y i).val + 1) % (2 * M) = 2 * M - 1 := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [h2]
      have h3 : 2 * M - 1 + 1 = 2 * M := by omega
      rw [h3, Nat.mod_self]
  · simp [hi]

/-- Concrete 2-link straight-line decimation `B_M : A_{2M} -> A_M`. -/
def blockMap {G : Type} [GaugeGroup G] {d M : Nat} (hM : 0 < M)
    (A : GaugeCfg G d (2 * M)) : GaugeCfg G d M :=
  fun y mu =>
    let x0 := coarseEmbed hM y
    let x1 := siteShift (by omega : 0 < 2 * M) x0 mu
    GaugeGroup.mul (A x0 mu) (A x1 mu)

/-- Theorem 10: Exact 2-edge locality of `blockMap`. -/
theorem blockMap_local {G : Type} [GaugeGroup G] {d M : Nat} (hM : 0 < M)
    (A B : GaugeCfg G d (2 * M)) (y : Site d M) (mu : Fin d)
    (h0 : A (coarseEmbed hM y) mu = B (coarseEmbed hM y) mu)
    (h1 : A (siteShift (by omega : 0 < 2 * M) (coarseEmbed hM y) mu) mu =
          B (siteShift (by omega : 0 < 2 * M) (coarseEmbed hM y) mu) mu) :
    blockMap hM A y mu = blockMap hM B y mu := by
  unfold blockMap
  dsimp only
  rw [h0, h1]

/-- Theorem 11: Exact gauge covariance of `blockMap`: `B_M(g |> A) = (g o iota) |> B_M(A)`. -/
theorem blockMap_gauge_covariant {G : Type} [GaugeGroup G] {d M : Nat} (hM : 0 < M)
    (g : GaugeTrans G d (2 * M)) (A : GaugeCfg G d (2 * M)) :
    blockMap hM (gaugeAct (by omega : 0 < 2 * M) g A) =
      gaugeAct hM (fun y => g (coarseEmbed hM y)) (blockMap hM A) := by
  funext y mu
  unfold blockMap gaugeAct
  dsimp only
  rw [coarseEmbed_shift_wrap hM y mu]
  let x0 := coarseEmbed hM y
  let x1 := siteShift (by omega : 0 < 2 * M) x0 mu
  let x2 := siteShift (by omega : 0 < 2 * M) x1 mu
  change GaugeGroup.mul
    (GaugeGroup.mul (GaugeGroup.mul (g x0) (A x0 mu)) (GaugeGroup.inv (g x1)))
    (GaugeGroup.mul (GaugeGroup.mul (g x1) (A x1 mu)) (GaugeGroup.inv (g x2))) =
    GaugeGroup.mul (GaugeGroup.mul (g x0) (GaugeGroup.mul (A x0 mu) (A x1 mu))) (GaugeGroup.inv (g x2))
  rw [GaugeGroup.mul_assoc (GaugeGroup.mul (g x0) (A x0 mu)),
      ← GaugeGroup.mul_assoc (GaugeGroup.inv (g x1)) (GaugeGroup.mul (g x1) (A x1 mu)),
      ← GaugeGroup.mul_assoc (GaugeGroup.inv (g x1)) (g x1) (A x1 mu),
      GaugeGroup.inv_mul_cancel, GaugeGroup.one_mul,
      ← GaugeGroup.mul_assoc, GaugeGroup.mul_assoc (g x0)]

/-- Theorem 12: Exact 8-edge 2x2 Wilson loop expansion of `plaqHolonomy (blockMap A)`. -/
theorem blockMap_plaquette_8edge {G : Type} [GaugeGroup G] {d M : Nat} (hM : 0 < M)
    (A : GaugeCfg G d (2 * M)) (y : Site d M) (mu nu : Fin d) :
    let h2M : 0 < 2 * M := by omega
    let x := coarseEmbed hM y
    let s := siteShift h2M
    plaqHolonomy hM (blockMap hM A) y mu nu =
      GaugeGroup.mul
        (GaugeGroup.mul
          (GaugeGroup.mul
            (GaugeGroup.mul (A x mu) (A (s x mu) mu))
            (GaugeGroup.mul (A (s (s x mu) mu) nu) (A (s (s (s x mu) mu) nu) nu)))
          (GaugeGroup.mul (GaugeGroup.inv (A (s (s (s x nu) nu) mu) mu))
                          (GaugeGroup.inv (A (s (s x nu) nu) mu))))
        (GaugeGroup.mul (GaugeGroup.inv (A (s x nu) nu)) (GaugeGroup.inv (A x nu))) := by
  intro h2M x s
  unfold plaqHolonomy blockMap
  rw [coarseEmbed_shift_wrap hM y mu, coarseEmbed_shift_wrap hM y nu,
      GaugeGroup.inv_mul_rev, GaugeGroup.inv_mul_rev]

def towerSize (M0 : Nat) : Nat → Nat
  | 0 => M0
  | m + 1 => 2 * towerSize M0 m

theorem towerSize_pos {M0 : Nat} (hM0 : 0 < M0) (m : Nat) : 0 < towerSize M0 m := by
  induction m with
  | zero => exact hM0
  | succ k ih => unfold towerSize; omega

def iteratedEmbed {d M0 : Nat} (hM0 : 0 < M0) (m : Nat) :
    (k : Nat) → Site d (towerSize M0 m) → Site d (towerSize M0 (m + k))
  | 0, y => y
  | k + 1, y => coarseEmbed (towerSize_pos hM0 (m + k)) (iteratedEmbed hM0 m k y)

def iteratedBlockMap {G : Type} [GaugeGroup G] {d M0 : Nat} (hM0 : 0 < M0) (m : Nat) :
    (k : Nat) → GaugeCfg G d (towerSize M0 (m + k)) → GaugeCfg G d (towerSize M0 m)
  | 0, A => A
  | k + 1, A => iteratedBlockMap hM0 m k (blockMap (towerSize_pos hM0 (m + k)) A)

/-- Theorem 13: Exact gauge covariance of the `k`-fold composed blocking map `B^(k)` for all `k >= 0`. -/
theorem iteratedBlockMap_gauge_covariant {G : Type} [GaugeGroup G] {d M0 : Nat} (hM0 : 0 < M0)
    (m k : Nat) (g : GaugeTrans G d (towerSize M0 (m + k)))
    (A : GaugeCfg G d (towerSize M0 (m + k))) :
    iteratedBlockMap hM0 m k (gaugeAct (towerSize_pos hM0 (m + k)) g A) =
      gaugeAct (towerSize_pos hM0 m) (fun y => g (iteratedEmbed hM0 m k y))
        (iteratedBlockMap hM0 m k A) := by
  induction k with
  | zero => rfl
  | succ j ih =>
      unfold iteratedBlockMap iteratedEmbed
      have hstep := blockMap_gauge_covariant (towerSize_pos hM0 (m + j)) g A
      change iteratedBlockMap hM0 m j (blockMap (towerSize_pos hM0 (m + j))
          (gaugeAct (by have := towerSize_pos hM0 (m + j); omega : 0 < 2 * towerSize M0 (m + j)) g A)) = _
      rw [hstep]
      exact ih (fun z => g (coarseEmbed (towerSize_pos hM0 (m + j)) z))
               (blockMap (towerSize_pos hM0 (m + j)) A)

-- ============================================================================
-- SECTION 3: WRAP-SAFE Z/NZ POTENTIAL METRIC & GENERALIZED r-STAPLE SUPPORT GEOMETRY
-- ============================================================================

def periodicDist (N a b : Nat) : Nat :=
  let a' := a % N
  let b' := b % N
  let diff := if a' ≤ b' then b' - a' else a' - b'
  Nat.min diff (N - diff)

/-- Theorem 14: Symmetry of periodic distance on `Z/NZ`. -/
theorem periodicDist_symm (N a b : Nat) : periodicDist N a b = periodicDist N b a := by
  unfold periodicDist
  dsimp only
  by_cases h1 : a % N ≤ b % N <;> by_cases h2 : b % N ≤ a % N <;> simp [h1, h2]
  have : a % N = b % N := by omega
  rw [this]

/-- Theorem 15: Wrap-safe triangle inequality for periodic distance on `Z/NZ`. -/
theorem periodicDist_triangle {N : Nat} (hN : 0 < N) (a b c : Nat) :
    periodicDist N a c ≤ periodicDist N a b + periodicDist N b c := by
  unfold periodicDist
  dsimp only
  simp only [Nat.min_def]
  have ha : a % N < N := Nat.mod_lt a hN
  have hb : b % N < N := Nat.mod_lt b hN
  have hc : c % N < N := Nat.mod_lt c hN
  split <;> split <;> split <;> split <;> split <;> split <;> omega

structure Plaquette (d N : Nat) where
  base : Site d N
  mu : Fin d
  nu : Fin d
  hmn : mu.val < nu.val

structure PosEdge (d N : Nat) where
  src : Site d N
  dir : Fin d

def edgeInPlaquette {d N : Nat} (hN : 0 < N) (e : PosEdge d N) (p : Plaquette d N) : Prop :=
  (e.src = p.base ∧ e.dir = p.mu) ∨
  (e.src = siteShift hN p.base p.mu ∧ e.dir = p.nu) ∨
  (e.src = siteShift hN p.base p.nu ∧ e.dir = p.mu) ∨
  (e.src = p.base ∧ e.dir = p.nu)

def plaqTouches {d N : Nat} (hN : 0 < N) (p q : Plaquette d N) : Prop :=
  ∃ e : PosEdge d N, edgeInPlaquette hN e p ∧ edgeInPlaquette hN e q

def plaqPotential {d N : Nat} (hd : 0 < d) (p : Plaquette d N) : Nat :=
  (p.base ⟨0, hd⟩).val

theorem edge_x0_range {d N : Nat} (hd : 0 < d) (hN : 0 < N)
    (e : PosEdge d N) (p : Plaquette d N) (he : edgeInPlaquette hN e p) :
    (e.src ⟨0, hd⟩).val = plaqPotential hd p ∨
    (e.src ⟨0, hd⟩).val = (plaqPotential hd p + 1) % N := by
  unfold plaqPotential
  rcases he with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
  · left; rw [hs]
  · rw [hs]; unfold siteShift
    by_cases h0 : (⟨0, hd⟩ : Fin d) = p.mu
    · right; simp [h0]
    · left; simp [h0]
  · rw [hs]; unfold siteShift
    by_cases h0 : (⟨0, hd⟩ : Fin d) = p.nu
    · right; simp [h0]
    · left; simp [h0]
  · left; rw [hs]

/-- Theorem 16: Wrap-safe `Z/NZ` potential Lipschitz bound: touching plaquettes differ by `<= 1` mod `N`. -/
theorem touch_step_potential_le_one {d N : Nat} (hd : 0 < d) (hN : 0 < N)
    (p q : Plaquette d N) (ht : plaqTouches hN p q) :
    periodicDist N (plaqPotential hd p) (plaqPotential hd q) ≤ 1 := by
  rcases ht with ⟨e, hep, heq⟩
  have hp := edge_x0_range hd hN e p hep
  have hq := edge_x0_range hd hN e q heq
  have hpv : plaqPotential hd p < N := (p.base ⟨0, hd⟩).isLt
  have hqv : plaqPotential hd q < N := (q.base ⟨0, hd⟩).isLt
  unfold periodicDist
  dsimp only
  simp only [Nat.min_def]
  rw [Nat.mod_eq_of_lt hpv, Nat.mod_eq_of_lt hqv]
  rcases hp with hp1 | hp2 <;> rcases hq with hq1 | hq2
  · have hEq : plaqPotential hd p = plaqPotential hd q := by omega
    rw [hEq]; split <;> split <;> omega
  · have hmod : plaqPotential hd p = (plaqPotential hd q + 1) % N := by omega
    by_cases hw : plaqPotential hd q + 1 < N
    · rw [Nat.mod_eq_of_lt hw] at hmod; split <;> split <;> omega
    · have hqN : plaqPotential hd q + 1 = N := by omega
      rw [hqN, Nat.mod_self] at hmod; split <;> split <;> omega
  · have hmod : plaqPotential hd q = (plaqPotential hd p + 1) % N := by omega
    by_cases hw : plaqPotential hd p + 1 < N
    · rw [Nat.mod_eq_of_lt hw] at hmod; split <;> split <;> omega
    · have hpN : plaqPotential hd p + 1 = N := by omega
      rw [hpN, Nat.mod_self] at hmod; split <;> split <;> omega
  · have hmod : (plaqPotential hd p + 1) % N = (plaqPotential hd q + 1) % N := by omega
    by_cases hpw : plaqPotential hd p + 1 < N <;> by_cases hqw : plaqPotential hd q + 1 < N
    · rw [Nat.mod_eq_of_lt hpw, Nat.mod_eq_of_lt hqw] at hmod; split <;> split <;> omega
    · have hqN : plaqPotential hd q + 1 = N := by omega
      rw [Nat.mod_eq_of_lt hpw, hqN, Nat.mod_self] at hmod; omega
    · have hpN : plaqPotential hd p + 1 = N := by omega
      rw [hpN, Nat.mod_self, Nat.mod_eq_of_lt hqw] at hmod; omega
    · have hpN : plaqPotential hd p + 1 = N := by omega
      have hqN : plaqPotential hd q + 1 = N := by omega
      split <;> split <;> omega

inductive TouchWalk {d N : Nat} (hN : 0 < N) : Plaquette d N → Plaquette d N → Nat → Prop
  | refl (p : Plaquette d N) : TouchWalk hN p p 0
  | step {p q r : Plaquette d N} {L : Nat} :
      plaqTouches hN p q → TouchWalk hN q r L → TouchWalk hN p r (L + 1)

theorem touchWalk_potential_lower {d N : Nat} (hd : 0 < d) (hN : 0 < N)
    {p q : Plaquette d N} {L : Nat} (w : TouchWalk hN p q L) :
    periodicDist N (plaqPotential hd p) (plaqPotential hd q) ≤ L := by
  induction w with
  | refl p =>
      unfold periodicDist; dsimp only; simp only [Nat.min_def]; split <;> split <;> omega
  | @step p1 p2 p3 len ht _ ih =>
      have h1 := touch_step_potential_le_one hd hN p1 p2 ht
      have htri := periodicDist_triangle hN (plaqPotential hd p1) (plaqPotential hd p2) (plaqPotential hd p3)
      omega

def canonicalPlaq {d N : Nat} (hd : 2 ≤ d) (hN : 0 < N) (t : Nat) : Plaquette d N where
  base := fun i => if i.val = 0 then ⟨t % N, Nat.mod_lt t hN⟩ else ⟨0, hN⟩
  mu := ⟨0, by omega⟩
  nu := ⟨1, by omega⟩
  hmn := Nat.zero_lt_one

theorem canonicalPlaq_touches_succ {d N : Nat} (hd : 2 ≤ d) (hN : 0 < N) (t : Nat) :
    plaqTouches hN (canonicalPlaq hd hN t) (canonicalPlaq hd hN (t + 1)) := by
  refine ⟨⟨(canonicalPlaq hd hN (t + 1)).base, ⟨1, by omega⟩⟩, ?_, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  right; left
  refine ⟨?_, rfl⟩
  funext i
  unfold canonicalPlaq siteShift
  by_cases hi : i.val = 0
  · have hfeq : i = ⟨0, by omega⟩ := Fin.ext hi
    simp only [hfeq, ite_true]
    apply Fin.ext
    dsimp only
    exact (Nat.mod_add_mod t N 1).symm
  · have hne : i ≠ ⟨0, by omega⟩ := fun h => hi (congrArg Fin.val h)
    simp [hi, hne]

theorem canonicalPlaq_walk_from {d N : Nat} (hd : 2 ≤ d) (hN : 0 < N) (a k : Nat) :
    TouchWalk hN (canonicalPlaq hd hN a) (canonicalPlaq hd hN (a + k)) k := by
  induction k generalizing a with
  | zero => simpa using TouchWalk.refl (canonicalPlaq hd hN a)
  | succ j ih =>
      have h1 := canonicalPlaq_touches_succ hd hN a
      have h2 := ih (a + 1)
      have hadd : a + 1 + j = a + (j + 1) := by omega
      rw [hadd] at h2
      exact TouchWalk.step h1 h2

/-- Theorem 17: Exact canonical plaquette touch-distance `dist_N(P_0^N, P_t^N) = t` for `2t <= N`. -/
theorem canonicalPlaquette_dist_eq {d N : Nat} (hd : 2 ≤ d) (hN : 0 < N) {t : Nat} (ht : 2 * t ≤ N) :
    TouchWalk hN (canonicalPlaq hd hN 0) (canonicalPlaq hd hN t) t ∧
    (∀ L, TouchWalk hN (canonicalPlaq hd hN 0) (canonicalPlaq hd hN t) L → t ≤ L) := by
  refine ⟨by simpa using canonicalPlaq_walk_from hd hN 0 t, fun L w => ?_⟩
  have hlow := touchWalk_potential_lower (by omega : 0 < d) hN w
  have h0 : plaqPotential (by omega : 0 < d) (canonicalPlaq hd hN 0) = 0 := by
    unfold plaqPotential canonicalPlaq; simp
  have ht0 : plaqPotential (by omega : 0 < d) (canonicalPlaq hd hN t) = t := by
    unfold plaqPotential canonicalPlaq; simp [Nat.mod_eq_of_lt (by omega : t < N)]
  rw [h0, ht0] at hlow
  unfold periodicDist at hlow
  dsimp only at hlow
  simp only [Nat.min_def] at hlow
  rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : t < N)] at hlow
  split at hlow <;> split at hlow <;> omega

/-- Theorem 18: Exact doubling of canonical plaquette touch-distance under scale doubling `M -> 2M`. -/
theorem canonicalPlaquette_dist_doubles {d M : Nat} (hd : 2 ≤ d) (hM : 0 < M) {t : Nat} (ht : 2 * t ≤ M) :
    (TouchWalk hM (canonicalPlaq hd hM 0) (canonicalPlaq hd hM t) t ∧
     ∀ L, TouchWalk hM (canonicalPlaq hd hM 0) (canonicalPlaq hd hM t) L → t ≤ L) ∧
    (TouchWalk (by omega : 0 < 2 * M) (canonicalPlaq hd (by omega : 0 < 2 * M) 0)
               (canonicalPlaq hd (by omega : 0 < 2 * M) (2 * t)) (2 * t) ∧
     ∀ L, TouchWalk (by omega : 0 < 2 * M) (canonicalPlaq hd (by omega : 0 < 2 * M) 0)
               (canonicalPlaq hd (by omega : 0 < 2 * M) (2 * t)) L → 2 * t ≤ L) :=
  ⟨canonicalPlaquette_dist_eq hd hM ht,
   canonicalPlaquette_dist_eq hd (by omega : 0 < 2 * M) (by omega : 2 * (2 * t) ≤ 2 * M)⟩

def rStapleLow (r tau : Int) : Nat → Int
  | 0 => tau
  | k + 1 => 2 * rStapleLow r tau k - r

def rStapleHigh (r tau : Int) : Nat → Int
  | 0 => tau + 1
  | k + 1 => 2 * rStapleHigh r tau k + r

/-- Theorem 19: Closed-form `k`-step `r`-staple support cone `[2^k tau - r(2^k-1), 2^k(tau+1) + r(2^k-1)]`. -/
theorem rStaple_support_interval_closed_form (r tau : Int) (k : Nat) :
    rStapleLow r tau k = (2 ^ k : Nat) * tau - r * ((2 ^ k : Nat) - 1) ∧
    rStapleHigh r tau k = (2 ^ k : Nat) * (tau + 1) + r * ((2 ^ k : Nat) - 1) := by
  induction k with
  | zero =>
      simp only [rStapleLow, rStapleHigh, Nat.pow_zero]
      omega
  | succ j ih =>
      rcases ih with ⟨ihl, ihr⟩
      unfold rStapleLow rStapleHigh
      rw [ihl, ihr, Nat.pow_succ]
      constructor <;> grind

def rStapleSepInt (r n k u : Nat) : Int :=
  ((2 ^ n * (2 * u) : Nat) : Int) - (((2 * r + 1) * 2 ^ k + 1 : Nat) : Int) + (2 * r : Int)

def inRStapleTouchEnvelope (N r k tau : Nat) (x0 : Nat) : Prop :=
  ∃ z : Int,
    rStapleLow (r : Int) (tau : Int) k - 1 ≤ z ∧
    z ≤ rStapleHigh (r : Int) (tau : Int) k ∧
    (x0 : Int) % (N : Int) = z % (N : Int)

/-- Theorem 20: Wrap-safe `k`-step `r`-staple separation lower bound on `N = 2^n M0`. -/
theorem rStaple_kStep_separation_lower {d M0 n k r u : Nat}
    (hd : 0 < d) (hM0 : 0 < M0) (hkn : k ≤ n) (hn : 1 ≤ n)
    (hu : r + 1 ≤ u) (hwin : 4 * u ≤ M0)
    {p q : Plaquette d (2 ^ n * M0)} {L : Nat}
    (hp : inRStapleTouchEnvelope (2 ^ n * M0) r k 0 (plaqPotential hd p))
    (hq : inRStapleTouchEnvelope (2 ^ n * M0) r k (2 ^ (n - k) * (2 * u)) (plaqPotential hd q))
    (w : TouchWalk (Nat.mul_pos (Nat.pow_pos (by omega : 0 < 2)) hM0) p q L) :
    rStapleSepInt r n k u ≤ (L : Int) ∧ 0 < rStapleSepInt r n k u := by
  have h2n_pos : 0 < 2 ^ n := Nat.pow_pos (by omega : 0 < 2)
  have h2k_le : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by omega : 0 < 2) hkn
  have h2n_ge2 : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega : 0 < 2) hn
    simpa using this
  have hpow_mul : 2 ^ k * (2 ^ (n - k) * (2 * u)) = 2 ^ n * (2 * u) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hkn]
  have hN_pos : 0 < 2 ^ n * M0 := Nat.mul_pos h2n_pos hM0
  have hwalk := touchWalk_potential_lower hd hN_pos w
  rcases hp with ⟨z1, hz1_lo, hz1_hi, hz1_mod⟩
  rcases hq with ⟨z2, hz2_lo, hz2_hi, hz2_mod⟩
  have hcf0 := rStaple_support_interval_closed_form (r : Int) 0 k
  have hcf1 := rStaple_support_interval_closed_form (r : Int) ((2 ^ (n - k) * (2 * u) : Nat) : Int) k
  simp only [Int.natCast_zero] at hz1_lo hz1_hi
  rw [hcf0.1] at hz1_lo; rw [hcf0.2] at hz1_hi
  rw [hcf1.1] at hz2_lo; rw [hcf1.2] at hz2_hi
  have hmul_int : ((2 ^ k : Nat) : Int) * ((2 ^ (n - k) * (2 * u) : Nat) : Int) = ((2 ^ n * (2 * u) : Nat) : Int) := by
    rw [← Int.natCast_mul, hpow_mul]
  have hpos : 0 < rStapleSepInt r n k u := by
    unfold rStapleSepInt
    have h2r1 : (2 * r + 1) * 2 ^ k ≤ (2 * r + 1) * 2 ^ n := Nat.mul_le_mul_left _ h2k_le
    have h2u_ge : 2 * r + 2 ≤ 2 * u := by omega
    have hprod : 2 ^ n * (2 * r + 2) ≤ 2 ^ n * (2 * u) := Nat.mul_le_mul_left _ h2u_ge
    grind
  let N := 2 ^ n * M0
  let D := rStapleSepInt r n k u
  have h4uN : 4 * (2 ^ n * u) ≤ N := by
    have : 2 ^ n * (4 * u) ≤ 2 ^ n * M0 := Nat.mul_le_mul_left _ hwin
    grind
  have h1 : ((2 ^ k : Nat) : Int) * (((2 ^ (n - k) * (2 * u) : Nat) : Int) + 1) =
      ((2 ^ n * (2 * u) : Nat) : Int) + ((2 ^ k : Nat) : Int) := by
    rw [Int.mul_add, Int.mul_one, hmul_int]
  rw [hmul_int] at hz2_lo
  rw [h1] at hz2_hi
  have hD_le_fwd : D ≤ z2 - z1 := by dsimp only [D, rStapleSepInt]; grind
  have hD_le_bwd : D ≤ (N : Int) - (z2 - z1) := by dsimp only [D, rStapleSepInt]; grind
  have hdiff_bounds : 0 < z2 - z1 ∧ z2 - z1 < (N : Int) := by omega
  have hx1_lt : plaqPotential hd p < N := (p.base ⟨0, hd⟩).isLt
  have hx2_lt : plaqPotential hd q < N := (q.base ⟨0, hd⟩).isLt
  have hdiff_mod : (((plaqPotential hd q : Int) - (plaqPotential hd p : Int)) % (N : Int)) = z2 - z1 := by
    calc ((plaqPotential hd q : Int) - (plaqPotential hd p : Int)) % (N : Int)
        = ((plaqPotential hd q : Int) % (N : Int) - (plaqPotential hd p : Int) % (N : Int)) % (N : Int) := by
            rw [Int.sub_emod]
      _ = (z2 % (N : Int) - z1 % (N : Int)) % (N : Int) := by rw [hz1_mod, hz2_mod]
      _ = (z2 - z1) % (N : Int) := by rw [← Int.sub_emod]
      _ = z2 - z1 := Int.emod_eq_of_lt (by omega) hdiff_bounds.2
  have hpd_ge : D ≤ (periodicDist N (plaqPotential hd p) (plaqPotential hd q) : Int) := by
    unfold periodicDist
    dsimp only
    simp only [Nat.min_def]
    rw [Nat.mod_eq_of_lt hx1_lt, Nat.mod_eq_of_lt hx2_lt]
    by_cases hle : plaqPotential hd p ≤ plaqPotential hd q
    · simp only [hle, ite_true]
      have heq : ((plaqPotential hd q : Int) - (plaqPotential hd p : Int)) = z2 - z1 := by
        rw [← hdiff_mod]
        exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      split <;> omega
    · simp only [hle, ite_false]
      have heq : ((N : Int) + (plaqPotential hd q : Int) - (plaqPotential hd p : Int)) = z2 - z1 := by
        have hadd : ((plaqPotential hd q : Int) - (plaqPotential hd p : Int)) % (N : Int) =
            ((N : Int) + (plaqPotential hd q : Int) - (plaqPotential hd p : Int)) % (N : Int) := by
          have : (N : Int) + (plaqPotential hd q : Int) - (plaqPotential hd p : Int) =
              ((plaqPotential hd q : Int) - (plaqPotential hd p : Int)) + (N : Int) := by omega
          rw [this, Int.add_emod_right]
        rw [hadd] at hdiff_mod
        rw [← hdiff_mod]
        exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      split <;> omega
  exact ⟨Int.le_trans hpd_ge (Int.ofNat_le.mpr hwalk), hpos⟩

/-- Theorem 21: Sharpness of the `r`-staple phase threshold `u >= r + 1`. -/
theorem rStaple_overlap_counterexample_below_threshold {r n : Nat}
    (_hr : 1 ≤ r) (hn : 2 * r ≤ 2 ^ n) :
    rStapleSepInt r n n r ≤ 0 := by
  unfold rStapleSepInt
  grind

/-- Theorem 22: Exact sharpness of the bare (`r = 0`) `k`-step separation bound `2^n(2u) - (2^k + 1)`. -/
theorem bare_kStep_separation_sharp {d M0 n k u : Nat}
    (hd : 2 ≤ d) (hM0 : 0 < M0) (hkn : k ≤ n) (hn : 1 ≤ n) (hu : 1 ≤ u) (hwin : 4 * u ≤ M0) :
    let N := 2 ^ n * M0
    let hN : 0 < N := Nat.mul_pos (Nat.pow_pos (by omega : 0 < 2)) hM0
    let D := 2 ^ n * (2 * u) - (2 ^ k + 1)
    let q := canonicalPlaq hd hN (2 ^ k)
    let q' := canonicalPlaq hd hN (2 ^ n * (2 * u) - 1)
    inRStapleTouchEnvelope N 0 k 0 (plaqPotential (by omega : 0 < d) q) ∧
    inRStapleTouchEnvelope N 0 k (2 ^ (n - k) * (2 * u)) (plaqPotential (by omega : 0 < d) q') ∧
    TouchWalk hN q q' D ∧
    (D : Int) = rStapleSepInt 0 n k u := by
  intro N hN D q q'
  have h2k_le : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by omega : 0 < 2) hkn
  have h2n_ge2 : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega : 0 < 2) hn
    simpa using this
  have hpow_mul : 2 ^ k * (2 ^ (n - k) * (2 * u)) = 2 ^ n * (2 * u) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hkn]
  have hlt1 : 2 ^ k < N := by
    have : 2 ^ n * 4 ≤ 2 ^ n * M0 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hlt2 : 2 ^ n * (2 * u) - 1 < N := by
    have h4 : 2 ^ n * (4 * u) ≤ 2 ^ n * M0 := Nat.mul_le_mul_left _ hwin
    have h2n2 : 2 ^ n * 2 ≤ 2 ^ n * (2 * u) := Nat.mul_le_mul_left _ (by omega)
    have h2n4 : 2 ^ n * (2 * u) ≤ 2 ^ n * (4 * u) := Nat.mul_le_mul_left _ (by omega)
    omega
  have h2n2 : 2 ^ n * 2 ≤ 2 ^ n * (2 * u) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨((2 ^ k : Nat) : Int), ?_, ?_, ?_⟩
    · simp only [Int.natCast_zero]; rw [(rStaple_support_interval_closed_form 0 0 k).1]; grind
    · simp only [Int.natCast_zero]; rw [(rStaple_support_interval_closed_form 0 0 k).2]; grind
    · unfold q plaqPotential canonicalPlaq; simp [Nat.mod_eq_of_lt hlt1]
  · refine ⟨((2 ^ n * (2 * u) - 1 : Nat) : Int), ?_, ?_, ?_⟩
    · simp only [Int.natCast_zero]; rw [(rStaple_support_interval_closed_form 0 ((2 ^ (n - k) * (2 * u) : Nat) : Int) k).1]
      have hmi : ((2 ^ k : Nat) : Int) * ((2 ^ (n - k) * (2 * u) : Nat) : Int) = ((2 ^ n * (2 * u) : Nat) : Int) := by
        rw [← Int.natCast_mul, hpow_mul]
      rw [hmi]; grind
    · simp only [Int.natCast_zero]; rw [(rStaple_support_interval_closed_form 0 ((2 ^ (n - k) * (2 * u) : Nat) : Int) k).2]
      have hmi : ((2 ^ k : Nat) : Int) * ((2 ^ (n - k) * (2 * u) : Nat) : Int) = ((2 ^ n * (2 * u) : Nat) : Int) := by
        rw [← Int.natCast_mul, hpow_mul]
      have h1 : ((2 ^ k : Nat) : Int) * (((2 ^ (n - k) * (2 * u) : Nat) : Int) + 1) =
          ((2 ^ n * (2 * u) : Nat) : Int) + ((2 ^ k : Nat) : Int) := by
        rw [Int.mul_add, Int.mul_one, hmi]
      rw [h1]; grind
    · unfold q' plaqPotential canonicalPlaq; simp [Nat.mod_eq_of_lt hlt2]
  · have hsum : 2 ^ k + D = 2 ^ n * (2 * u) - 1 := by unfold D; omega
    have hw := canonicalPlaq_walk_from hd hN (2 ^ k) D
    rw [hsum] at hw
    exact hw
  · unfold D rStapleSepInt; omega

theorem rStaple_envelope_monotone_left {N r k x0 : Nat}
    (h : inRStapleTouchEnvelope N r k 0 x0) :
    inRStapleTouchEnvelope N r (k + 1) 0 x0 := by
  rcases h with ⟨z, hlo, hhi, hmod⟩
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  refine ⟨z, ?_, ?_, hmod⟩
  · simp only [Int.natCast_zero] at hlo ⊢
    rw [(rStaple_support_interval_closed_form (r : Int) 0 k).1] at hlo
    rw [(rStaple_support_interval_closed_form (r : Int) 0 (k + 1)).1, Nat.pow_succ]
    grind
  · simp only [Int.natCast_zero] at hhi ⊢
    rw [(rStaple_support_interval_closed_form (r : Int) 0 k).2] at hhi
    rw [(rStaple_support_interval_closed_form (r : Int) 0 (k + 1)).2, Nat.pow_succ]
    grind

theorem rStaple_envelope_monotone_right {N r n k u x0 : Nat} (hk : k < n)
    (h : inRStapleTouchEnvelope N r k (2 ^ (n - k) * (2 * u)) x0) :
    inRStapleTouchEnvelope N r (k + 1) (2 ^ (n - (k + 1)) * (2 * u)) x0 := by
  rcases h with ⟨z, hlo, hhi, hmod⟩
  have hm1 : 2 ^ k * (2 ^ (n - k) * (2 * u)) = 2 ^ n * (2 * u) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hk)]
  have hm2 : 2 ^ (k + 1) * (2 ^ (n - (k + 1)) * (2 * u)) = 2 ^ n * (2 * u) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hk]
  have hmi1 : ((2 ^ k : Nat) : Int) * ((2 ^ (n - k) * (2 * u) : Nat) : Int) = ((2 ^ n * (2 * u) : Nat) : Int) := by
    rw [← Int.natCast_mul, hm1]
  have hmi2 : ((2 ^ (k + 1) : Nat) : Int) * ((2 ^ (n - (k + 1)) * (2 * u) : Nat) : Int) = ((2 ^ n * (2 * u) : Nat) : Int) := by
    rw [← Int.natCast_mul, hm2]
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  refine ⟨z, ?_, ?_, hmod⟩
  · rw [(rStaple_support_interval_closed_form (r : Int) _ k).1, hmi1] at hlo
    rw [(rStaple_support_interval_closed_form (r : Int) _ (k + 1)).1, hmi2, Nat.pow_succ]
    grind
  · rw [(rStaple_support_interval_closed_form (r : Int) _ k).2] at hhi
    rw [(rStaple_support_interval_closed_form (r : Int) _ (k + 1)).2]
    have e1 : ((2 ^ k : Nat) : Int) * (((2 ^ (n - k) * (2 * u) : Nat) : Int) + 1) =
        ((2 ^ n * (2 * u) : Nat) : Int) + ((2 ^ k : Nat) : Int) := by
      rw [Int.mul_add, Int.mul_one, hmi1]
    have e2 : ((2 ^ (k + 1) : Nat) : Int) * (((2 ^ (n - (k + 1)) * (2 * u) : Nat) : Int) + 1) =
        ((2 ^ n * (2 * u) : Nat) : Int) + ((2 ^ (k + 1) : Nat) : Int) := by
      rw [Int.mul_add, Int.mul_one, hmi2]
    rw [e1] at hhi; rw [e2, Nat.pow_succ]
    grind

/-- Theorem 23: Intermediate Remainder Support Certification (discharging v1 §8.5). -/
theorem intermediate_remainder_separation_pos {d M0 n k r u : Nat}
    (hd : 0 < d) (hM0 : 0 < M0) (hk : k < n) (hu : r + 1 ≤ u) (hwin : 4 * u ≤ M0)
    {p q : Plaquette d (2 ^ n * M0)} {L : Nat}
    (hp : inRStapleTouchEnvelope (2 ^ n * M0) r k 0 (plaqPotential hd p) ∨
          inRStapleTouchEnvelope (2 ^ n * M0) r (k + 1) 0 (plaqPotential hd p))
    (hq : inRStapleTouchEnvelope (2 ^ n * M0) r k (2 ^ (n - k) * (2 * u)) (plaqPotential hd q) ∨
          inRStapleTouchEnvelope (2 ^ n * M0) r (k + 1) (2 ^ (n - (k + 1)) * (2 * u)) (plaqPotential hd q))
    (w : TouchWalk (Nat.mul_pos (Nat.pow_pos (by omega : 0 < 2)) hM0) p q L) :
    rStapleSepInt r n (k + 1) u ≤ (L : Int) ∧ 0 < rStapleSepInt r n (k + 1) u := by
  have hp' : inRStapleTouchEnvelope (2 ^ n * M0) r (k + 1) 0 (plaqPotential hd p) := by
    rcases hp with h1 | h2
    · exact rStaple_envelope_monotone_left h1
    · exact h2
  have hq' : inRStapleTouchEnvelope (2 ^ n * M0) r (k + 1) (2 ^ (n - (k + 1)) * (2 * u)) (plaqPotential hd q) := by
    rcases hq with h1 | h2
    · exact rStaple_envelope_monotone_right hk h1
    · exact h2
  exact rStaple_kStep_separation_lower hd hM0 hk (by omega : 1 ≤ n) hu hwin hp' hq' w

-- ============================================================================
-- SECTION 4: ADVERSARIAL OBSTRUCTIONS (ALL 6 COUNTERMODELS & ANTI-BYPASS)
-- ============================================================================

/-- Theorem 24 (Countermodel 1 — Scalar Relabeling). -/
theorem countermodel1_scalar_relabeling
    (cov : Nat → Rat) (a q : Rat) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hknown : ∀ t, absQ (cov t) ≤ a * powQ q t) :
    ∃ (covIR R0 : Nat → Rat),
      (∀ t, cov t = covIR t + R0 t) ∧
      (∀ t, absQ (covIR t) ≤ (a + a) * powQ q t) ∧
      (∀ t, absQ (R0 t) ≤ a * powQ q t) := by
  refine ⟨fun t => cov t - a * powQ q t, fun t => a * powQ q t, ?_, ?_, ?_⟩
  · intro t; grind
  · intro t
    have hnn := Rat.mul_nonneg ha (powQ_nonneg hq t)
    have h1 := absQ_add_le (cov t) (-(a * powQ q t))
    have hneg : absQ (-(a * powQ q t)) = a * powQ q t := by
      rw [absQ_neg, absQ_of_nonneg hnn]
    have hsub : cov t - a * powQ q t = cov t + -(a * powQ q t) := by grind
    have hk := hknown t
    grind
  · intro t
    rw [absQ_of_nonneg (Rat.mul_nonneg ha (powQ_nonneg hq t))]
    grind

/-- Theorem 25 (Countermodel 2 — Sink Flow): a constant sink map annihilates all truncated correlators. -/
theorem countermodel2_sink_flow_trivial {F : Type} [Field F] {A B : Type} (c0 : B) (O1 O2 : B → F) :
    let sink : A → B := fun _ => c0
    ∀ x : A, O1 (sink x) * O2 (sink x) - O1 (sink x) * O2 (sink x) = 0 := by
  intro _ _; grind

/-- Theorem 26 (Countermodel 3 — Per-Volume Constants Are Vacuous). -/
theorem countermodel3_per_volume_vacuous (cov : Nat → Rat) {q : Rat} (hq : 0 < q) (N : Nat) :
    ∃ C : Rat, 0 ≤ C ∧ ∀ t, t < N → absQ (cov t) ≤ C * powQ q t := by
  induction N with
  | zero =>
      refine ⟨0, by decide, fun t ht => False.elim (Nat.not_lt_zero t ht)⟩
  | succ m ih =>
      rcases ih with ⟨Cm, hCm, hbound⟩
      let Cn := maxQ Cm (absQ (cov m) / powQ q m)
      have hqpm : 0 < powQ q m := powQ_pos hq m
      have hL := le_maxQ_left Cm (absQ (cov m) / powQ q m)
      have hR := le_maxQ_right Cm (absQ (cov m) / powQ q m)
      refine ⟨Cn, by grind, fun t ht => ?_⟩
      by_cases hlt : t < m
      · have h1 := hbound t hlt
        have h2 := mul_le_mul_of_nonneg_right_Q hL (Rat.le_of_lt (powQ_pos hq t))
        grind
      · have heq : t = m := by omega
        subst heq
        have hmul := mul_le_mul_of_nonneg_right_Q hR (Rat.le_of_lt hqpm)
        have hcancel : (absQ (cov t) / powQ q t) * powQ q t = absQ (cov t) := by grind
        grind

/-- Theorem 27 (Countermodel 4 — Depth-Zero Circularity / Odd-Separation Obstruction). -/
theorem countermodel4_odd_dyadic_needs_depth_zero (j n u : Nat)
    (h : 2 * j + 1 = 2 ^ n * u) : n = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc] at h
      omega

/-- Theorem 28 (Countermodel 5 — v1 Fixed-Beta Multiscale Collapse to `n = 1`). -/
theorem countermodel5_v1_n1_collapse {M0 n u : Nat}
    (hM0 : 4 ≤ M0) (hn : 1 ≤ n) (hu : 1 ≤ u) (hwin : 4 * u ≤ M0) :
    let M0' := 2 ^ (n - 1) * M0
    let u' := 2 ^ (n - 1) * u
    4 ≤ M0' ∧ 1 ≤ u' ∧ 4 * u' ≤ M0' ∧
    2 ^ 1 * M0' = 2 ^ n * M0 ∧ 2 ^ 1 * u' = 2 ^ n * u := by
  intro M0' u'
  have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by omega)
  have hpow : 2 ^ 1 * 2 ^ (n - 1) = 2 ^ n := by
    rw [← Nat.pow_add, Nat.add_comm, Nat.sub_add_cancel hn]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.le_trans hM0 (Nat.le_mul_of_pos_left M0 (by omega))
  · exact Nat.le_trans hu (Nat.le_mul_of_pos_left u (by omega))
  · show 4 * (2 ^ (n - 1) * u) ≤ 2 ^ (n - 1) * M0
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left (2 ^ (n - 1)) hwin
  · show 2 ^ 1 * (2 ^ (n - 1) * M0) = 2 ^ n * M0
    rw [← Nat.mul_assoc, hpow]
  · show 2 ^ 1 * (2 ^ (n - 1) * u) = 2 ^ n * u
    rw [← Nat.mul_assoc, hpow]

/-- Theorem 29 (v2 Domain Injectivity / Non-Collapse): `(M0, n, u) |-> (2^n M0, beta_IR + gamma * n, 2^n u)` is injective. -/
theorem v2_domain_injective_no_collapse {betaIR gamma : Rat} (hgam : 0 < gamma)
    {M1 M2 n1 n2 u1 u2 : Nat}
    (hN : 2 ^ n1 * M1 = 2 ^ n2 * M2)
    (hB : betaIR + gamma * (n1 : Rat) = betaIR + gamma * (n2 : Rat))
    (hT : 2 ^ n1 * u1 = 2 ^ n2 * u2) :
    M1 = M2 ∧ n1 = n2 ∧ u1 = u2 := by
  have h2 : (n1 : Rat) = (n2 : Rat) := by grind
  have hn : n1 = n2 := natCast_inj_Q h2
  subst hn
  have h2n : 0 < 2 ^ n1 := Nat.pow_pos (by omega : 0 < 2)
  exact ⟨Nat.eq_of_mul_eq_mul_left h2n hN, rfl, Nat.eq_of_mul_eq_mul_left h2n hT⟩

/-- Theorem 30 (v2 Strong-Coupling Exit): for any finite strong-coupling radius `beta_sc`,
    the asymptotically free trajectory `beta_IR + gamma * n` exits `(-inf, beta_sc]` in finite depth. -/
theorem v2_strong_coupling_exit {betaIR gamma betaSC : Rat} (hgam : 0 < gamma) :
    ∃ n0 : Nat, ∀ n : Nat, n0 ≤ n → betaSC < betaIR + gamma * (n : Rat) := by
  let q : Rat := (betaSC - betaIR) / gamma
  let n0 : Nat := q.num.natAbs + 1
  refine ⟨n0, fun n hn => ?_⟩
  have hq_lt_n0 : q < (n0 : Rat) := rat_lt_natCast_succ_natAbs q
  have hn0_le_n : (n0 : Rat) ≤ (n : Rat) := natCast_le_Q hn
  have hq_lt_n : q < (n : Rat) := by grind
  have hmul := mul_lt_mul_of_pos_left_Q hq_lt_n hgam
  have hqmul : gamma * q = betaSC - betaIR := by unfold q; grind
  grind

/-- Theorem 31 (v2 Triangle-Inequality Anti-Bypass Theorem):
    if `|c_0^(n)(u)| >= delta0 > 0` for all `n >= 1`, then NO triangle-inequality bound
    `|c_0^(n)(u)| + |c_1^(n)(u)| <= C2 * q0^u * g_0(n)^(2(m+2))` can hold for all `n >= 1`. -/
theorem v2_triangle_inequality_anti_bypass {uIR b0 delta0 C2 q0 : Rat}
    (_hu : 0 < uIR) (hb : 0 < b0) (hd : 0 < delta0) (_hC2 : 0 ≤ C2) (_hq0 : 0 ≤ q0)
    (u m : Nat) (c0 c1 : Nat → Rat)
    (hnonvanish : ∀ n, 1 ≤ n → delta0 ≤ absQ (c0 n)) :
    ¬(∀ n, 1 ≤ n →
        absQ (c0 n) + absQ (c1 n) ≤ C2 * powQ q0 u * powQ (afCouplingSq uIR b0 n 0) (m + 2)) := by
  intro hall
  let B : Rat := C2 * powQ q0 u / delta0
  let M : Rat := maxQ 1 B
  have hM_ge1 : (1 : Rat) ≤ M := le_maxQ_left 1 B
  have hM_geB : B ≤ M := le_maxQ_right 1 B
  obtain ⟨n0, hn0⟩ := v2_strong_coupling_exit (betaIR := uIR) (gamma := b0) (betaSC := M) hb
  let n : Nat := Nat.max 1 n0
  have hn1 : 1 ≤ n := Nat.le_max_left 1 n0
  have hnn0 : n0 ≤ n := Nat.le_max_right 1 n0
  have hU_gt_M : M < invCoupling uIR b0 n 0 := by
    unfold invCoupling; rw [Nat.sub_zero]; exact hn0 n hnn0
  have hU_gt1 : (1 : Rat) < invCoupling uIR b0 n 0 := by grind
  have hU_pos : (0 : Rat) < invCoupling uIR b0 n 0 := by grind
  have hUpow_ge_U : invCoupling uIR b0 n 0 ≤ powQ (invCoupling uIR b0 n 0) (m + 2) := by
    have hge1 : ∀ k : Nat, (1 : Rat) ≤ powQ (invCoupling uIR b0 n 0) k := by
      intro k
      induction k with
      | zero => simp only [powQ]; grind
      | succ j ih =>
          change (1 : Rat) ≤ powQ (invCoupling uIR b0 n 0) j * invCoupling uIR b0 n 0
          have hstep := mul_le_mul_of_nonneg_left_Q (Rat.le_of_lt hU_gt1) (by grind : 0 ≤ powQ (invCoupling uIR b0 n 0) j)
          grind
    have h1 := hge1 (m + 1)
    change invCoupling uIR b0 n 0 ≤ powQ (invCoupling uIR b0 n 0) (m + 1) * invCoupling uIR b0 n 0
    have hstep := mul_le_mul_of_nonneg_right_Q h1 (Rat.le_of_lt hU_pos)
    grind
  have hUpow_gt_B : B < powQ (invCoupling uIR b0 n 0) (m + 2) := by grind
  have hUpow_pos : (0 : Rat) < powQ (invCoupling uIR b0 n 0) (m + 2) := powQ_pos hU_pos (m + 2)
  have hmul := mul_lt_mul_of_pos_left_Q hUpow_gt_B hd
  have hBmul : delta0 * B = C2 * powQ q0 u := by unfold B; grind
  have hmul2 : C2 * powQ q0 u < delta0 * powQ (invCoupling uIR b0 n 0) (m + 2) := by rw [← hBmul]; exact hmul
  have hdiv := mul_lt_mul_of_pos_right_Q hmul2 (one_div_pos_Q hUpow_pos)
  have hcancel : (delta0 * powQ (invCoupling uIR b0 n 0) (m + 2)) * (1 / powQ (invCoupling uIR b0 n 0) (m + 2)) = delta0 := by grind
  rw [hcancel] at hdiv
  have hrhs_eq : C2 * powQ q0 u * powQ (afCouplingSq uIR b0 n 0) (m + 2) =
      C2 * powQ q0 u * (1 / powQ (invCoupling uIR b0 n 0) (m + 2)) := by
    unfold afCouplingSq
    rw [powQ_one_div (by grind)]
  have htri := hall n hn1
  rw [hrhs_eq] at htri
  have hc0 := hnonvanish n hn1
  have hc1 := absQ_nonneg (c1 n)
  grind

-- ============================================================================
-- SECTION 5: FINITE-SPACE PUSHFORWARD TOWER, WF TELESCOPING & v2 GATE SOUNDNESS
-- ============================================================================

structure FiniteProb (M : Nat) where
  w : Fin M → Rat
  nonneg : ∀ i, 0 ≤ w i
  sum_one : sumRange (fun k => if h : k < M then w ⟨k, h⟩ else 0) M = 1

def finExp {M : Nat} (mu : FiniteProb M) (O : Fin M → Rat) : Rat :=
  sumRange (fun k => if h : k < M then mu.w ⟨k, h⟩ * O ⟨k, h⟩ else 0) M

def finCov {M : Nat} (mu : FiniteProb M) (O1 O2 : Fin M → Rat) : Rat :=
  finExp mu (fun x => O1 x * O2 x) - finExp mu O1 * finExp mu O2

def finPushWeight {M K : Nat} (mu : FiniteProb M) (B : Fin M → Fin K) (y : Fin K) : Rat :=
  sumRange (fun k => if h : k < M then (if B ⟨k, h⟩ = y then mu.w ⟨k, h⟩ else 0) else 0) M

theorem sumRange_swap {F : Type} [Field F] (f : Nat → Nat → F) (K M : Nat) :
    sumRange (fun j => sumRange (fun k => f j k) M) K =
      sumRange (fun k => sumRange (fun j => f j k) K) M := by
  induction K with
  | zero =>
      simp only [sumRange]
      induction M with
      | zero => rfl
      | succ m ih =>
          change 0 = sumRange (fun k => 0) m + 0
          rw [← ih]; grind
  | succ k ih =>
      change sumRange (fun j => sumRange (fun r => f j r) M) k + sumRange (fun r => f k r) M =
        sumRange (fun r => sumRange (fun j => f j r) k + f k r) M
      rw [ih]
      clear ih
      induction M with
      | zero => simp only [sumRange]; grind
      | succ m ihm =>
          change (sumRange (fun r => sumRange (fun j => f j r) k) m + sumRange (fun j => f j m) k) +
            (sumRange (fun r => f k r) m + f k m) =
            sumRange (fun r => sumRange (fun j => f j r) k + f k r) m + (sumRange (fun j => f j m) k + f k m)
          rw [← ihm]; grind

theorem sumRange_fin_indicator {F : Type} [Field F] {K : Nat} (y : Fin K) (v : F) :
    sumRange (fun j => if h : j < K then (if y = ⟨j, h⟩ then v else 0) else 0) K = v := by
  have aux : ∀ r : Nat, r ≤ K →
      sumRange (fun j => if h : j < K then (if y = ⟨j, h⟩ then v else 0) else 0) r =
        if y.val < r then v else 0 := by
    intro r hr
    induction r with
    | zero => simp [sumRange]
    | succ m ih =>
        simp only [sumRange, ih (by omega)]
        have hm : m < K := by omega
        simp only [hm, dite_true]
        by_cases hlt : y.val < m
        · have hne : y ≠ ⟨m, hm⟩ := fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega
          have hlt2 : y.val < m + 1 := by omega
          simp [hlt, hne, hlt2]; grind
        · by_cases heq : y.val = m
          · have hfeq : y = ⟨m, hm⟩ := Fin.ext heq
            simp [hfeq]; grind
          · have hne : y ≠ ⟨m, hm⟩ := fun h => heq (congrArg Fin.val h)
            have hlt2 : ¬(y.val < m + 1) := by omega
            simp [hlt, hne, hlt2]; grind
  have h := aux K (Nat.le_refl K)
  have hltK : y.val < K := y.isLt
  simp [hltK] at h
  exact h

theorem sumRange_zero_Q (M : Nat) : sumRange (fun _ => (0 : Rat)) M = 0 := by
  induction M with
  | zero => rfl
  | succ m ih => simp only [sumRange, ih]; grind

def finPushforward {M K : Nat} (mu : FiniteProb M) (B : Fin M → Fin K) : FiniteProb K where
  w := finPushWeight mu B
  nonneg y := by
    unfold finPushWeight
    have hsum : sumRange (fun _ => (0 : Rat)) M ≤
        sumRange (fun k => if h : k < M then (if B ⟨k, h⟩ = y then mu.w ⟨k, h⟩ else 0) else 0) M := by
      apply sumRange_le_sumRange_Q
      intro k _
      split
      · split
        · exact mu.nonneg _
        · grind
      · grind
    rw [sumRange_zero_Q M] at hsum
    exact hsum
  sum_one := by
    unfold finPushWeight
    have h1 : sumRange (fun j => if hj : j < K then
        sumRange (fun k => if hk : k < M then (if B ⟨k, hk⟩ = ⟨j, hj⟩ then mu.w ⟨k, hk⟩ else 0) else 0) M else 0) K =
        sumRange (fun j => sumRange (fun k => if hj : j < K then
          (if hk : k < M then (if B ⟨k, hk⟩ = ⟨j, hj⟩ then mu.w ⟨k, hk⟩ else 0) else 0) else 0) M) K := by
      apply sumRange_congr; intro j hj; simp only [hj, dite_true]
    rw [h1, sumRange_swap]
    have h2 : sumRange (fun k => sumRange (fun j => if hj : j < K then
        (if hk : k < M then (if B ⟨k, hk⟩ = ⟨j, hj⟩ then mu.w ⟨k, hk⟩ else 0) else 0) else 0) K) M =
        sumRange (fun k => if hk : k < M then mu.w ⟨k, hk⟩ else 0) M := by
      apply sumRange_congr
      intro k hk
      simp only [hk, dite_true]
      exact sumRange_fin_indicator (B ⟨k, hk⟩) (mu.w ⟨k, hk⟩)
    rw [h2]
    exact mu.sum_one

theorem finExp_pushforward {M K : Nat} (mu : FiniteProb M) (B : Fin M → Fin K) (O : Fin K → Rat) :
    finExp (finPushforward mu B) O = finExp mu (fun x => O (B x)) := by
  unfold finExp finPushforward finPushWeight
  dsimp only
  have h1 : sumRange (fun j => if hj : j < K then
      sumRange (fun k => if hk : k < M then (if B ⟨k, hk⟩ = ⟨j, hj⟩ then mu.w ⟨k, hk⟩ else 0) else 0) M * O ⟨j, hj⟩ else 0) K =
      sumRange (fun j => sumRange (fun k => if hj : j < K then
        (if hk : k < M then (if B ⟨k, hk⟩ = ⟨j, hj⟩ then mu.w ⟨k, hk⟩ * O ⟨j, hj⟩ else 0) else 0) else 0) M) K := by
    apply sumRange_congr
    intro j hj
    simp only [hj, dite_true]
    have hcomm : sumRange (fun k => if hk : k < M then (if B ⟨k, hk⟩ = ⟨j, hj⟩ then mu.w ⟨k, hk⟩ else 0) else 0) M * O ⟨j, hj⟩ =
        O ⟨j, hj⟩ * sumRange (fun k => if hk : k < M then (if B ⟨k, hk⟩ = ⟨j, hj⟩ then mu.w ⟨k, hk⟩ else 0) else 0) M := by grind
    rw [hcomm, ← sumRange_mul_left]
    apply sumRange_congr
    intro k hk
    simp only [hk, dite_true]
    by_cases heq : B ⟨k, hk⟩ = ⟨j, hj⟩
    · simp [heq]; exact Rat.mul_comm _ _
    · simp [heq]
  rw [h1, sumRange_swap]
  apply sumRange_congr
  intro k hk
  simp only [hk, dite_true]
  have h2 : sumRange (fun j => if hj : j < K then
      (if B ⟨k, hk⟩ = ⟨j, hj⟩ then mu.w ⟨k, hk⟩ * O ⟨j, hj⟩ else 0) else 0) K =
      sumRange (fun j => if hj : j < K then
      (if B ⟨k, hk⟩ = ⟨j, hj⟩ then mu.w ⟨k, hk⟩ * O (B ⟨k, hk⟩) else 0) else 0) K := by
    apply sumRange_congr
    intro j hj
    simp only [hj, dite_true]
    by_cases heq : B ⟨k, hk⟩ = ⟨j, hj⟩
    · rw [heq]
    · simp [heq]
  rw [h2]
  exact sumRange_fin_indicator (B ⟨k, hk⟩) (mu.w ⟨k, hk⟩ * O (B ⟨k, hk⟩))

/-- Theorem 32: Exact pushforward probability preservation AND 3-term truncated-covariance transport. -/
theorem finitePushforward_isProb_and_cov_transport {M K : Nat}
    (mu : FiniteProb M) (B : Fin M → Fin K) (O1 O2 : Fin K → Rat) :
    sumRange (fun j => if hj : j < K then (finPushforward mu B).w ⟨j, hj⟩ else 0) K = 1 ∧
    finCov (finPushforward mu B) O1 O2 = finCov mu (fun x => O1 (B x)) (fun x => O2 (B x)) := by
  refine ⟨(finPushforward mu B).sum_one, ?_⟩
  unfold finCov
  rw [finExp_pushforward mu B (fun y => O1 y * O2 y),
      finExp_pushforward mu B O1,
      finExp_pushforward mu B O2]

/-- Theorem 33: Wave-function-renormalized telescoping preserves `c 0` whenever `Z 0 = 1`. -/
theorem wf_renormalized_telescoping {F : Type} [Field F] (c Z : Nat → F) (hZ0 : Z 0 = 1) (n : Nat) :
    let cZ : Nat → F := fun k => c k / (Z k * Z k)
    let RZ : Nat → F := fun k => cZ k - cZ (k + 1)
    c 0 = cZ n + sumRange RZ n := by
  intro cZ RZ
  rw [sumRange_telescope cZ n]
  have h0 : cZ 0 = c 0 := by unfold cZ; rw [hZ0]; grind
  grind

/-- Packaged bounded class observable (eliminating v1's unpackaged `Measurable f` and `L^2` omissions). -/
structure BoundedObs (G : Type) where
  fn : G → Rat
  bound : Rat
  bound_nonneg : 0 ≤ bound
  bounded : ∀ g : G, absQ (fn g) ≤ bound

structure AFMultiscaleRGGate (r : Nat) (c : Nat → Nat → Nat → Nat → Rat) where
  uIR : Rat
  b0 : Rat
  huIR : 0 < uIR
  hb0 : 0 < b0
  C1 : Rat
  C2 : Rat
  hC1 : 0 ≤ C1
  hC2 : 0 ≤ C2
  qIR : Rat
  qUV : Rat
  hqIR_pos : 0 < qIR
  hqIR_lt1 : qIR < 1
  hqUV_pos : 0 < qUV
  hqUV_lt1 : qUV < 1
  orderSub2 : Nat
  Z : Nat → Nat → Nat → Rat
  hZ0 : ∀ M0 n, Z M0 n 0 = 1
  irBound : ∀ M0 n u, 4 * (r + 1) ≤ M0 → 1 ≤ n → r + 1 ≤ u → 4 * u ≤ M0 →
    absQ (c M0 n n u / (Z M0 n n * Z M0 n n)) ≤ C1 * powQ qIR u
  uvBound : ∀ M0 n k u, 4 * (r + 1) ≤ M0 → 1 ≤ n → k < n → r + 1 ≤ u → 4 * u ≤ M0 →
    absQ (c M0 n k u / (Z M0 n k * Z M0 n k) - c M0 n (k + 1) u / (Z M0 n (k + 1) * Z M0 n (k + 1))) ≤
      C2 * powQ qUV u * powQ (afCouplingSq uIR b0 n k) (orderSub2 + 2)

/-- Theorem 34 (Main Conditional Theorem — v2 Asymptotically Free Multiscale RG Gate Soundness). -/
theorem af_multiscale_gate_soundness {r : Nat} {c : Nat → Nat → Nat → Nat → Rat}
    (G : AFMultiscaleRGGate r c)
    {M0 n u : Nat} (hM0 : 4 * (r + 1) ≤ M0) (hn : 1 ≤ n) (hu : r + 1 ≤ u) (hwin : 4 * u ≤ M0) :
    absQ (c M0 n 0 u) ≤
      (G.C1 + G.C2 / (((G.orderSub2 + 1 : Nat) : Rat) * G.b0 * powQ G.uIR (G.orderSub2 + 1))) *
        powQ (maxQ G.qIR G.qUV) u := by
  let cZ : Nat → Rat := fun k => c M0 n k u / (G.Z M0 n k * G.Z M0 n k)
  let RZ : Nat → Rat := fun k => cZ k - cZ (k + 1)
  have htel : c M0 n 0 u = cZ n + sumRange RZ n :=
    wf_renormalized_telescoping (fun k => c M0 n k u) (G.Z M0 n) (G.hZ0 M0 n) n
  rw [htel]
  have htri := absQ_add_le (cZ n) (sumRange RZ n)
  have hsum_tri := absQ_sumRange_le RZ n
  have hqmax_ir : powQ G.qIR u ≤ powQ (maxQ G.qIR G.qUV) u :=
    powQ_le_powQ (by have := G.hqIR_pos; grind) (le_maxQ_left G.qIR G.qUV) u
  have hqmax_uv : powQ G.qUV u ≤ powQ (maxQ G.qIR G.qUV) u :=
    powQ_le_powQ (by have := G.hqUV_pos; grind) (le_maxQ_right G.qIR G.qUV) u
  have hIR_b := G.irBound M0 n u hM0 hn hu hwin
  have hIR_s := mul_le_mul_of_nonneg_left_Q hqmax_ir G.hC1
  have hUV_term : ∀ k, k < n →
      absQ (RZ k) ≤ (G.C2 * powQ (maxQ G.qIR G.qUV) u) *
        powQ (afCouplingSq G.uIR G.b0 n k) (G.orderSub2 + 2) := by
    intro k hk
    have h1 := G.uvBound M0 n k u hM0 hn hk hu hwin
    have h2 := mul_le_mul_of_nonneg_left_Q hqmax_uv G.hC2
    have hpow_pos := powQ_pos (af_coupling_sq_pos G.huIR G.hb0 n k) (G.orderSub2 + 2)
    have h3 := mul_le_mul_of_nonneg_right_Q h2 (Rat.le_of_lt hpow_pos)
    grind
  have hs1 := sumRange_le_sumRange_Q hUV_term
  rw [sumRange_mul_left] at hs1
  have hqmax_pos : 0 < maxQ G.qIR G.qUV := by
    have := G.hqIR_pos; have := le_maxQ_left G.qIR G.qUV; grind
  have hpref_nn : 0 ≤ G.C2 * powQ (maxQ G.qIR G.qUV) u :=
    Rat.mul_nonneg G.hC2 (by have := powQ_pos hqmax_pos u; grind)
  have hUV_sum := mul_le_mul_of_nonneg_left_Q (af_coupling_pow_sum_bound G.huIR G.hb0 G.orderSub2 n) hpref_nn
  have hden_pos : 0 < ((G.orderSub2 + 1 : Nat) : Rat) * G.b0 * powQ G.uIR (G.orderSub2 + 1) :=
    Rat.mul_pos (Rat.mul_pos (natCast_pos_Q (Nat.succ_pos _)) G.hb0) (powQ_pos G.huIR _)
  have hclean : (G.C2 * powQ (maxQ G.qIR G.qUV) u) *
      (1 / (((G.orderSub2 + 1 : Nat) : Rat) * G.b0 * powQ G.uIR (G.orderSub2 + 1))) =
      (G.C2 / (((G.orderSub2 + 1 : Nat) : Rat) * G.b0 * powQ G.uIR (G.orderSub2 + 1))) *
        powQ (maxQ G.qIR G.qUV) u := by grind
  grind

/-- Exact rational non-collapsing witness tower (`Witness W3`). -/
def witnessW3Tower (_M0 n k u : Nat) : Rat :=
  powQ (1 / 2 : Rat) u *
    (1 + sumRange (fun j => powQ (1 / ((2 : Rat) + ((j + 1 : Nat) : Rat))) 2) (n - k))

/-- Theorem 35 (Non-Vacuity Witness W3): `witnessW3Tower` satisfies every clause of
    `AFMultiscaleRGGate` yielding `|c_0^(n)(u)| <= (3/2) * (1/2)^u`. -/
theorem concrete_af_gate_witness :
    ∃ G : AFMultiscaleRGGate 0 witnessW3Tower,
      G.uIR = 2 ∧ G.b0 = 1 ∧
      ∀ M0 n u, 4 ≤ M0 → 1 ≤ n → 1 ≤ u → 4 * u ≤ M0 →
        absQ (witnessW3Tower M0 n 0 u) ≤ (3 / 2 : Rat) * powQ (1 / 2 : Rat) u := by
  let G : AFMultiscaleRGGate 0 witnessW3Tower := {
    uIR := 2
    b0 := 1
    huIR := by grind
    hb0 := by grind
    C1 := 1
    C2 := 1
    hC1 := by grind
    hC2 := by grind
    qIR := 1 / 2
    qUV := 1 / 2
    hqIR_pos := by grind
    hqIR_lt1 := by grind
    hqUV_pos := by grind
    hqUV_lt1 := by grind
    orderSub2 := 0
    Z := fun _ _ _ => 1
    hZ0 := fun _ _ => rfl
    irBound := fun M0 n u _ _ _ _ => by
      unfold witnessW3Tower
      rw [Nat.sub_self]
      simp only [sumRange]
      have h1 : powQ (1 / 2 : Rat) u * (1 + 0) / (1 * 1) = powQ (1 / 2 : Rat) u := by grind
      rw [h1, absQ_of_nonneg (powQ_nonneg (by grind : (0 : Rat) ≤ 1 / 2) u)]
      grind
    uvBound := fun M0 n k u _ _ hk _ _ => by
      unfold witnessW3Tower
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub]
      simp only [sumRange]
      have hidx : n - (k + 1) + 1 = n - k := by omega
      have hcoupl : powQ (1 / ((2 : Rat) + ((n - (k + 1) + 1 : Nat) : Rat))) 2 =
          powQ (afCouplingSq (2 : Rat) 1 n k) 2 := by
        unfold afCouplingSq invCoupling
        rw [hidx]; grind
      have hdiff : powQ (1 / 2 : Rat) u * (1 + (sumRange (fun j => powQ (1 / ((2 : Rat) + ((j + 1 : Nat) : Rat))) 2) (n - (k + 1)) +
            powQ (1 / ((2 : Rat) + ((n - (k + 1) + 1 : Nat) : Rat))) 2)) / (1 * 1) -
          powQ (1 / 2 : Rat) u * (1 + sumRange (fun j => powQ (1 / ((2 : Rat) + ((j + 1 : Nat) : Rat))) 2) (n - (k + 1))) / (1 * 1) =
          powQ (1 / 2 : Rat) u * powQ (afCouplingSq (2 : Rat) 1 n k) 2 := by
        rw [hcoupl]; grind
      rw [hdiff]
      have hpos_c := powQ_pos (af_coupling_sq_pos (by grind : (0 : Rat) < 2) (by grind : (0 : Rat) < 1) n k) 2
      have hnn := Rat.mul_nonneg (powQ_nonneg (by grind : (0 : Rat) ≤ 1 / 2) u) (Rat.le_of_lt hpos_c)
      rw [absQ_of_nonneg hnn]
      grind
  }
  refine ⟨G, rfl, rfl, fun M0 n u hM0 hn hu hwin => ?_⟩
  have hsound := af_multiscale_gate_soundness G (by omega : 4 * (0 + 1) ≤ M0) hn (by omega) hwin
  have hconst : G.C1 + G.C2 / (((G.orderSub2 + 1 : Nat) : Rat) * G.b0 * powQ G.uIR (G.orderSub2 + 1)) = (3 / 2 : Rat) := by
    change (1 : Rat) + 1 / (((1 : Nat) : Rat) * 1 * (1 * 2)) = 3 / 2
    grind
  have hmax : maxQ G.qIR G.qUV = (1 / 2 : Rat) := by unfold maxQ; grind
  rw [hconst, hmax] at hsound
  exact hsound

-- ============================================================================
-- SECTION 6: CONCRETE Z2 GAUGE LADDER, EXACT TRANSFER-MATRIX IDENTITY & WITNESS W1
-- ============================================================================

instance : GaugeGroup Bool where
  mul := xor
  one := false
  inv x := x
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_inv_cancel a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

structure Z2LadderCfg (N : Nat) where
  U : Fin N → Bool
  D : Fin N → Bool
  V : Fin N → Bool

structure Z2LadderGauge (N : Nat) where
  gTop : Fin N → Bool
  gBot : Fin N → Bool

def ladderSucc {N : Nat} (hN : 0 < N) (x : Fin N) : Fin N :=
  ⟨(x.val + 1) % N, Nat.mod_lt _ hN⟩

def z2LadderAct {N : Nat} (hN : 0 < N) (g : Z2LadderGauge N) (A : Z2LadderCfg N) : Z2LadderCfg N where
  U x := xor (xor (g.gTop x) (A.U x)) (g.gTop (ladderSucc hN x))
  D x := xor (xor (g.gBot x) (A.D x)) (g.gBot (ladderSucc hN x))
  V x := xor (xor (g.gTop x) (A.V x)) (g.gBot x)

def z2LadderPlaq {N : Nat} (hN : 0 < N) (A : Z2LadderCfg N) (x : Fin N) : Bool :=
  xor (xor (xor (A.U x) (A.V (ladderSucc hN x))) (A.D x)) (A.V x)

def z2LadderBlock {M : Nat} (_hM : 0 < M) (A : Z2LadderCfg (2 * M)) : Z2LadderCfg M where
  U y := xor (A.U ⟨2 * y.val, by omega⟩) (A.U ⟨2 * y.val + 1, by omega⟩)
  D y := xor (A.D ⟨2 * y.val, by omega⟩) (A.D ⟨2 * y.val + 1, by omega⟩)
  V y := A.V ⟨2 * y.val, by omega⟩

/-- Theorem 36: On the periodic `Z2` gauge ladder, plaquette holonomy is strictly gauge-invariant
    AND 2-link decimation produces the exact adjacent plaquette product `W^{(1)}_y = W_{2y} * W_{2y+1}`. -/
theorem z2_ladder_holonomy_and_decimation {M : Nat} (hM : 0 < M)
    (g : Z2LadderGauge (2 * M)) (A : Z2LadderCfg (2 * M)) (x : Fin (2 * M)) (y : Fin M) :
    z2LadderPlaq (by omega : 0 < 2 * M) (z2LadderAct (by omega : 0 < 2 * M) g A) x =
      z2LadderPlaq (by omega : 0 < 2 * M) A x ∧
    z2LadderPlaq hM (z2LadderBlock hM A) y =
      xor (z2LadderPlaq (by omega : 0 < 2 * M) A ⟨2 * y.val, by omega⟩)
          (z2LadderPlaq (by omega : 0 < 2 * M) A ⟨2 * y.val + 1, by omega⟩) := by
  constructor
  · unfold z2LadderPlaq z2LadderAct
    dsimp only
    generalize g.gTop x = a; generalize g.gTop (ladderSucc (by omega : 0 < 2 * M) x) = b
    generalize g.gBot x = c; generalize g.gBot (ladderSucc (by omega : 0 < 2 * M) x) = d
    generalize A.U x = u; generalize A.D x = w; generalize A.V x = v1
    generalize A.V (ladderSucc (by omega : 0 < 2 * M) x) = v2
    cases a <;> cases b <;> cases c <;> cases d <;> cases u <;> cases w <;> cases v1 <;> cases v2 <;> rfl
  · unfold z2LadderPlaq z2LadderBlock
    dsimp only
    have hsucc1 : ladderSucc (by omega : 0 < 2 * M) ⟨2 * y.val, by omega⟩ = ⟨2 * y.val + 1, by omega⟩ := by
      apply Fin.ext; unfold ladderSucc; dsimp only
      exact Nat.mod_eq_of_lt (by omega)
    have hsucc2 : ladderSucc (by omega : 0 < 2 * M) ⟨2 * y.val + 1, by omega⟩ =
        ⟨2 * (ladderSucc hM y).val, by omega⟩ := by
      apply Fin.ext; unfold ladderSucc; dsimp only
      by_cases hlast : y.val + 1 < M
      · rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega)]; omega
      · have hyM : y.val + 1 = M := by omega
        rw [hyM, Nat.mod_self]
        have : 2 * y.val + 1 + 1 = 2 * M := by omega
        rw [this, Nat.mod_self]
    rw [hsucc1, hsucc2]
    generalize A.U ⟨2 * y.val, by omega⟩ = u0
    generalize A.U ⟨2 * y.val + 1, by omega⟩ = u1
    generalize A.D ⟨2 * y.val, by omega⟩ = d0
    generalize A.D ⟨2 * y.val + 1, by omega⟩ = d1
    generalize A.V ⟨2 * y.val, by omega⟩ = v0
    generalize A.V ⟨2 * y.val + 1, by omega⟩ = v1
    generalize A.V ⟨2 * (ladderSucc hM y).val, by omega⟩ = v2
    cases u0 <;> cases u1 <;> cases d0 <;> cases d1 <;> cases v0 <;> cases v1 <;> cases v2 <;> rfl

/-- Theorem 37: Exact algebraic covariance identity for any 2x2 diagonalizable transfer matrix over any field `F`. -/
theorem transfer_matrix_exact_cov_identity {F : Type} [Field F]
    (a b g d rL rNL rN rm : F) (h1rN : 1 + rN ≠ 0) (hrm : rm ≠ 0) :
    (a * a + b * g * (rL + rNL) + d * d * (rN / (rm * rm))) / (1 + rN) -
      ((a + d * (rN / rm)) / (1 + rN)) * ((a + d * (rN / rm)) / (1 + rN)) =
    (b * g * (rL + rNL)) / (1 + rN) +
      (rN * ((a - d / rm) * (a - d / rm))) / ((1 + rN) * (1 + rN)) := by
  grind

/-- Exact integer 2x2 matrix for fast kernel-certified transfer-matrix powers (`Z`, `E1_num`, `E2_num`). -/
structure Mat2Z where
  a : Int
  b : Int
  c : Int
  d : Int

def Mat2Z.mul (M N : Mat2Z) : Mat2Z where
  a := M.a * N.a + M.b * N.c
  b := M.a * N.b + M.b * N.d
  c := M.c * N.a + M.d * N.c
  d := M.c * N.b + M.d * N.d

def Mat2Z.id : Mat2Z := ⟨1, 0, 0, 1⟩

def Mat2Z.pow (M : Mat2Z) : Nat → Mat2Z
  | 0 => Mat2Z.id
  | n + 1 => Mat2Z.mul (Mat2Z.pow M n) M

def Mat2Z.tr (M : Mat2Z) : Int := M.a + M.d

def T522Z : Mat2Z := ⟨5, 2, 2, 2⟩
def M522Z : Mat2Z := ⟨5, -2, 2, -2⟩

def ladderCovNumZ (N L m : Nat) : Int :=
  let Z := (T522Z.pow N).tr
  let Mm := M522Z.pow m
  let E1n := (Mat2Z.mul Mm (T522Z.pow (N - m))).tr
  let E2n := (Mat2Z.mul (Mat2Z.mul Mm (T522Z.pow (L - m))) (Mat2Z.mul Mm (T522Z.pow (N - L - m)))).tr
  E2n * Z - E1n * E1n

def ladderCovDenZ (N : Nat) : Int :=
  let Z := (T522Z.pow N).tr
  Z * Z

/-- Theorem 38 (Exact Integer/Rational Witness W1 — Unrenormalized Perimeter/Gap Amplification on `T = [[5,2],[2,2]]`):
    certifies exact numerator/denominator of `c_0, c_1, c_2` at `N = 16, L = 8` and `c_2 > 18 * c_0`. -/
theorem witness_T522_unrenormalized_amplification :
    ladderCovDenZ 16 = 7958661109952043104206849 ∧
    ladderCovNumZ 16 8 1 = 6065132175452086272 ∧
    ladderCovNumZ 16 8 2 = 9097731489583706112 ∧
    ladderCovNumZ 16 8 4 = 111454344324329352192 ∧
    18 * ladderCovNumZ 16 8 1 < ladderCovNumZ 16 8 4 := by
  decide

end WilsonRGInterface
