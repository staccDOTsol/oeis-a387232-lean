/-
OEIS A387232 (formal-conjectures#12847):
Lexicographically Earliest Up-Down Coprime Sequence -
Universal Prime Extension, First-Term Exactness, and
Exact Missing-Number / Missing-Prime Peak Obstruction.

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Definitions match `FormalConjectures/OEIS/387232.lean` verbatim:
- `ValidSeq s`: 1-indexed sequence of positive, distinct integers with
  `Nat.gcd (s n) (s (n + 1)) = 1` for all `n >= 1`, and
  `s (2 * n) > s (2 * n - 1) ∧ s (2 * n) > s (2 * n + 1)` for all `n >= 1`.
- `IsLexEarliest a`: `ValidSeq a` and at each `n >= 1`, `a n <= x` for every
  `x > 0` extendable to a `ValidSeq` with the same prefix `1..n-1`.

Main proved theorems (ALL `a, n, k, m, p : Nat`, zero gaps):
1. **`euclid_exists_prime_gt`:** Self-contained Euclid infinitude of primes.
2. **`extend_from_odd`:** Any valid prefix `a 1..a (2*k)` together with an unused
   `m >= 1` satisfying `m < a (2*k)` and `Nat.gcd (a (2*k)) m = 1` extends to
   an infinite `ValidSeq` using strictly increasing primes above the prefix max.
3. **`first_term_eq_one`:** For every `a` with `IsLexEarliest a`, **`a 1 = 1`**.
4. **`valley_le_unused_coprime`:** For every `a` with `IsLexEarliest a`, `k >= 1`,
   and unused `m >= 1` with `m < a (2*k)` and `Nat.gcd (a (2*k)) m = 1`,
   **`a (2*k + 1) ≤ m`**.
5. **`missing_forces_peak_not_coprime`:** If `m >= 1` is the least positive
   integer missing from `a`, then `2 ≤ m` and there exists `N >= 1` such that
   for ALL `k >= N`, **`m < a (2*k) ∧ 1 < Nat.gcd (a (2*k)) m`**.
6. **`missing_prime_forces_peaks_divisible`:** If a prime `p` is the least
   missing positive integer in `a`, then there exists `N >= 1` such that for
   ALL `k >= N`, **`p ∣ a (2*k) ∧ ¬ (p ∣ a (2*k + 1))`**.
7. **`prefix_16_ok`:** Kernel-verified finite prefix check for the first 16 terms
   `[1, 3, 2, 5, 4, 7, 6, 11, 8, 13, 9, 16, 15, 17, 10, 19]` (`0` axioms).

Honest scope: proves exact extendability, `a 1 = 1`, the greedy valley bound,
and exact peak-gcd / peak-divisibility obstructions for any least missing value
(and any least missing prime). Full surjectivity of A387232 onto `N >= 1`
remains open.
-/

namespace OeisA387232

/-- A sequence `s : Nat -> Nat` (1-indexed) is valid if all terms for `n >= 1` are
positive, distinct, neighboring terms are coprime, and `s (2 * n)` strictly exceeds
both `s (2 * n - 1)` and `s (2 * n + 1)` for all `n >= 1`. -/
def ValidSeq (s : Nat → Nat) : Prop :=
  (∀ n, 1 ≤ n → 0 < s n) ∧
  (∀ i, 1 ≤ i → ∀ j, 1 ≤ j → s i = s j → i = j) ∧
  (∀ n, 1 ≤ n → Nat.gcd (s n) (s (n + 1)) = 1) ∧
  (∀ n, 1 ≤ n → s (2 * n - 1) < s (2 * n) ∧ s (2 * n + 1) < s (2 * n))

/-- A valid sequence `a` is lexicographically earliest if at each `n >= 1`,
`a n <= x` for every positive `x` extendable to a valid infinite sequence matching
`a` on `1..n-1`. -/
def IsLexEarliest (a : Nat → Nat) : Prop :=
  ValidSeq a ∧
  ∀ n, 1 ≤ n → ∀ x, 0 < x →
    (∃ s : Nat → Nat, ValidSeq s ∧ (∀ i, 1 ≤ i → i < n → s i = a i) ∧ s n = x) →
    a n ≤ x

/-! ## Self-contained prime infrastructure -/

/-- Elementary primality predicate. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

private theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => exact by decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

private theorem dvd_fac_of_le {d n : Nat} (hd : 1 ≤ d) (hdn : d ≤ n) : d ∣ fac n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [fac]
    by_cases h : d = n + 1
    · subst h; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

private theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have hcomp : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hp
        refine ⟨hn, fun d hd => ?_⟩
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = n
          · exact Or.inr h2
          · exact absurd ⟨d, hd, h1, h2⟩ hno
      rcases hcomp with ⟨d, hdvd, hne1, hnen⟩
      have hpos : 0 < d := by
        cases d with
        | zero =>
          simp only [Nat.zero_dvd] at hdvd; omega
        | succ d' => omega
      have hd_ge2 : 2 ≤ d := by omega
      have hd_lt : d < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hnen
      rcases ih d hd_lt hd_ge2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdvd⟩

/-- **Theorem 1 (`euclid_exists_prime_gt`):**
For every `n : Nat`, there exists a prime `p > n`. -/
theorem euclid_exists_prime_gt (n : Nat) : ∃ p, n < p ∧ IsPrime p := by
  have hge2 : 2 ≤ fac n + 1 := by
    have := fac_pos n; omega
  rcases exists_prime_dvd hge2 with ⟨p, hp, hdvd⟩
  refine ⟨p, ?_, hp⟩
  by_cases hle : p ≤ n
  · exfalso
    have h1 : p ∣ fac n := dvd_fac_of_le (by have := hp.1; omega) hle
    have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp hdvd
    have := Nat.le_of_dvd (by omega) h2
    have := hp.1; omega
  · omega

theorem gcd_prime_of_not_dvd {p x : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ x) :
    Nat.gcd p x = 1 := by
  have hd : Nat.gcd p x ∣ p := Nat.gcd_dvd_left p x
  cases hp.2 _ hd with
  | inl h1 => exact h1
  | inr hpeq =>
    exfalso
    apply hnd
    rw [← hpeq]
    exact Nat.gcd_dvd_right p x

theorem coprime_of_prime_gt {p x : Nat} (hp : IsPrime p) (hx1 : 1 ≤ x) (hx2 : x < p) :
    Nat.gcd p x = 1 := by
  apply gcd_prime_of_not_dvd hp
  intro hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

theorem coprime_of_distinct_primes {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.gcd p q = 1 := by
  apply gcd_prime_of_not_dvd hp
  intro hdvd
  cases hq.2 _ hdvd with
  | inl h1 => have := hp.1; omega
  | inr hpeq => exact hne hpeq

/-- Strictly increasing sequence of primes all strictly greater than `B`. -/
noncomputable def primeAbove (B : Nat) : Nat → Nat
  | 0 => Classical.choose (euclid_exists_prime_gt B)
  | t + 1 => Classical.choose (euclid_exists_prime_gt (primeAbove B t))

theorem primeAbove_gt_B (B t : Nat) : B < primeAbove B t := by
  induction t with
  | zero => exact (Classical.choose_spec (euclid_exists_prime_gt B)).1
  | succ t ih =>
    have h : primeAbove B t < primeAbove B (t + 1) :=
      (Classical.choose_spec (euclid_exists_prime_gt (primeAbove B t))).1
    omega

theorem primeAbove_prime (B t : Nat) : IsPrime (primeAbove B t) := by
  cases t with
  | zero => exact (Classical.choose_spec (euclid_exists_prime_gt B)).2
  | succ t => exact (Classical.choose_spec (euclid_exists_prime_gt (primeAbove B t))).2

theorem primeAbove_strictMono (B : Nat) {i j : Nat} (hij : i < j) :
    primeAbove B i < primeAbove B j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep : primeAbove B j < primeAbove B (j + 1) :=
      (Classical.choose_spec (euclid_exists_prime_gt (primeAbove B j))).1
    by_cases h : i = j
    · subst h; exact hstep
    · have := ih (by omega); omega

theorem primeAbove_inj (B : Nat) {i j : Nat} (h : primeAbove B i = primeAbove B j) : i = j := by
  rcases Nat.lt_or_ge i j with hlt | hge
  · have := primeAbove_strictMono B hlt; omega
  · rcases Nat.lt_or_ge j i with hlt' | hge'
    · have := primeAbove_strictMono B hlt'; omega
    · omega

/-- Upper bound on a finite prefix `f 1..n`. -/
private def prefixMax (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (prefixMax f n) (f (n + 1))

private theorem le_prefixMax (f : Nat → Nat) {i n : Nat} (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    f i ≤ prefixMax f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [prefixMax]
    by_cases h : i = n + 1
    · subst h; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

/-- Helper mapping tail indices `idx >= 2 * k + 2` to `primeAbove B` indices,
swapping each pair `(2 * k + 2 * t, 2 * k + 2 * t + 1)` so peaks beat neighbors. -/
private def tailIdx (k idx : Nat) : Nat :=
  let d := idx - (2 * k + 2)
  if d % 2 = 0 then d + 1 else d - 1

private theorem tailIdx_inj (k i j : Nat) (h : tailIdx k i = tailIdx k j)
    (hi : 2 * k + 2 ≤ i) (hj : 2 * k + 2 ≤ j) : i = j := by
  simp only [tailIdx] at h
  by_cases h1 : (i - (2 * k + 2)) % 2 = 0 <;> by_cases h2 : (j - (2 * k + 2)) % 2 = 0
  · simp only [h1, h2, ite_true] at h; omega
  · simp only [h1, h2, ite_true, ite_false] at h; omega
  · simp only [h1, h2, ite_true, ite_false] at h; omega
  · simp only [h1, h2, ite_false] at h; omega

private theorem tailIdx_ne_succ (k i : Nat) (hi : 2 * k + 2 ≤ i) :
    tailIdx k i ≠ tailIdx k (i + 1) := by
  intro h
  have := tailIdx_inj k i (i + 1) h hi (by omega)
  omega

/-- **Theorem 2 (`extend_from_odd`):**
Any valid sequence `a`, any `k >= 1`, and any `m >= 1` unused in `a 1..a (2 * k)`
with `m < a (2 * k)` and `Nat.gcd (a (2 * k)) m = 1` admits an infinite `ValidSeq s`
matching `a` on `1..2 * k` with `s (2 * k + 1) = m`. -/
theorem extend_from_odd (a : Nat → Nat) (ha : ValidSeq a) (k m : Nat) (hk : 1 ≤ k)
    (hm : 1 ≤ m) (hunused : ∀ i, 1 ≤ i → i ≤ 2 * k → a i ≠ m)
    (hlt : m < a (2 * k)) (hcop : Nat.gcd (a (2 * k)) m = 1) :
    ∃ s : Nat → Nat, ValidSeq s ∧ (∀ i, 1 ≤ i → i ≤ 2 * k → s i = a i) ∧ s (2 * k + 1) = m := by
  let B := max m (prefixMax a (2 * k))
  let s : Nat → Nat := fun idx =>
    if idx ≤ 2 * k then a idx
    else if idx = 2 * k + 1 then m
    else primeAbove B (tailIdx k idx)
  have hs_prefix : ∀ i, 1 ≤ i → i ≤ 2 * k → s i = a i := by
    intro i _ hi2
    simp only [s, hi2, ite_true]
  have hs_odd : s (2 * k + 1) = m := by
    have h1 : ¬ (2 * k + 1 ≤ 2 * k) := by omega
    simp only [s, h1, ite_false, ite_true]
  have hs_tail : ∀ i, 2 * k + 2 ≤ i → s i = primeAbove B (tailIdx k i) := by
    intro i hi
    have h1 : ¬ (i ≤ 2 * k) := by omega
    have h2 : i ≠ 2 * k + 1 := by omega
    simp only [s, h1, h2, ite_false]
  have hle_B_prefix : ∀ i, 1 ≤ i → i ≤ 2 * k → a i ≤ B := by
    intro i hi1 hi2
    exact Nat.le_trans (le_prefixMax a hi1 hi2) (Nat.le_max_right _ _)
  have hle_B_m : m ≤ B := Nat.le_max_left _ _
  refine ⟨s, ⟨?_, ?_, ?_, ?_⟩, hs_prefix, hs_odd⟩
  · -- positivity
    intro n hn
    by_cases h1 : n ≤ 2 * k
    · rw [hs_prefix n hn h1]; exact ha.1 n hn
    · by_cases h2 : n = 2 * k + 1
      · subst h2; rw [hs_odd]; omega
      · rw [hs_tail n (by omega)]
        have := primeAbove_gt_B B (tailIdx k n); omega
  · -- injectivity
    intro i hi j hj hij
    by_cases hi1 : i ≤ 2 * k
    · rw [hs_prefix i hi hi1] at hij
      by_cases hj1 : j ≤ 2 * k
      · rw [hs_prefix j hj hj1] at hij; exact ha.2.1 i hi j hj hij
      · by_cases hj2 : j = 2 * k + 1
        · subst hj2; rw [hs_odd] at hij; exact absurd hij (hunused i hi hi1)
        · rw [hs_tail j (by omega)] at hij
          have hb := hle_B_prefix i hi hi1
          have hp := primeAbove_gt_B B (tailIdx k j)
          omega
    · by_cases hi2 : i = 2 * k + 1
      · subst hi2; rw [hs_odd] at hij
        by_cases hj1 : j ≤ 2 * k
        · rw [hs_prefix j hj hj1] at hij; exact absurd hij.symm (hunused j hj hj1)
        · by_cases hj2 : j = 2 * k + 1
          · exact hj2.symm
          · rw [hs_tail j (by omega)] at hij
            have hp := primeAbove_gt_B B (tailIdx k j)
            omega
      · rw [hs_tail i (by omega)] at hij
        by_cases hj1 : j ≤ 2 * k
        · rw [hs_prefix j hj hj1] at hij
          have hb := hle_B_prefix j hj hj1
          have hp := primeAbove_gt_B B (tailIdx k i)
          omega
        · by_cases hj2 : j = 2 * k + 1
          · subst hj2; rw [hs_odd] at hij
            have hp := primeAbove_gt_B B (tailIdx k i)
            omega
          · rw [hs_tail j (by omega)] at hij
            exact tailIdx_inj k i j (primeAbove_inj B hij) (by omega) (by omega)
  · -- adjacent coprimality
    intro n hn
    by_cases h1 : n + 1 ≤ 2 * k
    · rw [hs_prefix n hn (by omega), hs_prefix (n + 1) (by omega) h1]
      exact ha.2.2.1 n hn
    · by_cases h2 : n = 2 * k
      · subst h2
        rw [hs_prefix (2 * k) (by omega) (by omega), hs_odd]
        exact hcop
      · by_cases h3 : n = 2 * k + 1
        · subst h3
          rw [hs_odd, hs_tail (2 * k + 2) (by omega)]
          rw [Nat.gcd_comm]
          have hp := primeAbove_prime B (tailIdx k (2 * k + 2))
          have hgt := primeAbove_gt_B B (tailIdx k (2 * k + 2))
          exact coprime_of_prime_gt hp hm (by omega)
        · rw [hs_tail n (by omega), hs_tail (n + 1) (by omega)]
          exact coprime_of_distinct_primes
            (primeAbove_prime B (tailIdx k n))
            (primeAbove_prime B (tailIdx k (n + 1)))
            (fun heq => tailIdx_ne_succ k n (by omega) (primeAbove_inj B heq))
  · -- peak > both neighbors
    intro n hn
    by_cases h1 : n < k
    · rw [hs_prefix (2 * n - 1) (by omega) (by omega),
          hs_prefix (2 * n) (by omega) (by omega),
          hs_prefix (2 * n + 1) (by omega) (by omega)]
      exact ha.2.2.2 n hn
    · by_cases h2 : n = k
      · subst h2
        rw [hs_prefix (2 * n - 1) (by omega) (by omega),
            hs_prefix (2 * n) (by omega) (by omega),
            hs_odd]
        exact ⟨(ha.2.2.2 n hk).1, hlt⟩
      · rw [hs_tail (2 * n) (by omega), hs_tail (2 * n + 1) (by omega)]
        have hidx_peak : tailIdx k (2 * n) = 2 * (n - k) - 1 := by
          simp only [tailIdx]
          have hd : (2 * n - (2 * k + 2)) % 2 = 0 := by omega
          simp only [hd, ite_true]; omega
        have hidx_right : tailIdx k (2 * n + 1) = 2 * (n - k) - 2 := by
          simp only [tailIdx]
          have hd : (2 * n + 1 - (2 * k + 2)) % 2 = 1 := by omega
          simp only [hd, (by decide : ¬ (1 = 0)), ite_false]; omega
        have hright : primeAbove B (tailIdx k (2 * n + 1)) < primeAbove B (tailIdx k (2 * n)) := by
          apply primeAbove_strictMono B; omega
        by_cases h3 : n = k + 1
        · subst h3
          have heq_idx : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
          rw [heq_idx, hs_odd]
          have hgt := primeAbove_gt_B B (tailIdx k (2 * (k + 1)))
          exact ⟨by omega, hright⟩
        · rw [hs_tail (2 * n - 1) (by omega)]
          have hidx_left : tailIdx k (2 * n - 1) = 2 * (n - k) - 4 := by
            simp only [tailIdx]
            have hd : (2 * n - 1 - (2 * k + 2)) % 2 = 1 := by omega
            simp only [hd, (by decide : ¬ (1 = 0)), ite_false]; omega
          have hleft : primeAbove B (tailIdx k (2 * n - 1)) < primeAbove B (tailIdx k (2 * n)) := by
            apply primeAbove_strictMono B; omega
          exact ⟨hleft, hright⟩

/-- **Theorem 3 (`first_term_eq_one`):**
For every `a` with `IsLexEarliest a`, **`a 1 = 1`**. -/
theorem first_term_eq_one (a : Nat → Nat) (ha : IsLexEarliest a) : a 1 = 1 := by
  let s : Nat → Nat := fun idx =>
    if idx = 1 then 1 else primeAbove 1 (tailIdx 0 idx)
  have hs_valid : ValidSeq s := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n hn
      by_cases h : n = 1
      · subst h; simp [s]
      · simp only [s, h, ite_false]
        have := primeAbove_gt_B 1 (tailIdx 0 n); omega
    · intro i hi j hj hij
      by_cases hi1 : i = 1
      · subst hi1
        by_cases hj1 : j = 1
        · exact hj1.symm
        · simp only [s, hj1, ite_true, ite_false] at hij
          have := primeAbove_gt_B 1 (tailIdx 0 j); omega
      · by_cases hj1 : j = 1
        · subst hj1
          simp only [s, hi1, ite_true, ite_false] at hij
          have := primeAbove_gt_B 1 (tailIdx 0 i); omega
        · simp only [s, hi1, hj1, ite_false] at hij
          exact tailIdx_inj 0 i j (primeAbove_inj 1 hij) (by omega) (by omega)
    · intro n hn
      by_cases h : n = 1
      · subst h
        simp only [s, ite_true, (by decide : ¬ (2 = 1)), ite_false]
        rw [Nat.gcd_comm]
        exact coprime_of_prime_gt (primeAbove_prime 1 (tailIdx 0 2)) (by omega)
          (primeAbove_gt_B 1 (tailIdx 0 2))
      · have hne2 : n + 1 ≠ 1 := by omega
        simp only [s, h, hne2, ite_false]
        exact coprime_of_distinct_primes
          (primeAbove_prime 1 (tailIdx 0 n))
          (primeAbove_prime 1 (tailIdx 0 (n + 1)))
          (fun heq => tailIdx_ne_succ 0 n (by omega) (primeAbove_inj 1 heq))
    · intro n hn
      have hpeak : 2 * n ≠ 1 := by omega
      have hright_ne : 2 * n + 1 ≠ 1 := by omega
      simp only [s, hpeak, hright_ne, ite_false]
      have hidx_peak : tailIdx 0 (2 * n) = 2 * n - 1 := by
        simp only [tailIdx]
        have hd : (2 * n - 2) % 2 = 0 := by omega
        simp only [hd, ite_true]; omega
      have hidx_right : tailIdx 0 (2 * n + 1) = 2 * n - 2 := by
        simp only [tailIdx]
        have hd : (2 * n + 1 - 2) % 2 = 1 := by omega
        simp only [hd, (by decide : ¬ (1 = 0)), ite_false]; omega
      have hright : primeAbove 1 (tailIdx 0 (2 * n + 1)) < primeAbove 1 (tailIdx 0 (2 * n)) := by
        apply primeAbove_strictMono 1; omega
      by_cases h1 : n = 1
      · subst h1
        simp only [ite_true]
        have := primeAbove_gt_B 1 (tailIdx 0 2)
        exact ⟨by omega, hright⟩
      · have hleft_ne : 2 * n - 1 ≠ 1 := by omega
        simp only [hleft_ne, ite_false]
        have hidx_left : tailIdx 0 (2 * n - 1) = 2 * n - 4 := by
          simp only [tailIdx]
          have hd : (2 * n - 1 - 2) % 2 = 1 := by omega
          simp only [hd, (by decide : ¬ (1 = 0)), ite_false]; omega
        have hleft : primeAbove 1 (tailIdx 0 (2 * n - 1)) < primeAbove 1 (tailIdx 0 (2 * n)) := by
          apply primeAbove_strictMono 1; omega
        exact ⟨hleft, hright⟩
  have hle : a 1 ≤ 1 := ha.2 1 (by omega) 1 (by omega)
    ⟨s, hs_valid, fun i h1 h2 => by omega, by simp [s]⟩
  have hpos : 0 < a 1 := ha.1.1 1 (by omega)
  omega

/-- **Theorem 4 (`valley_le_unused_coprime`):**
For every `a` with `IsLexEarliest a`, `k >= 1`, and unused `m >= 1` with
`m < a (2 * k)` and `Nat.gcd (a (2 * k)) m = 1`, **`a (2 * k + 1) ≤ m`**. -/
theorem valley_le_unused_coprime (a : Nat → Nat) (ha : IsLexEarliest a) (k m : Nat)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hunused : ∀ i, 1 ≤ i → i ≤ 2 * k → a i ≠ m)
    (hlt : m < a (2 * k)) (hcop : Nat.gcd (a (2 * k)) m = 1) :
    a (2 * k + 1) ≤ m := by
  rcases extend_from_odd a ha.1 k m hk hm hunused hlt hcop with ⟨s, hs, hpre, hsodd⟩
  exact ha.2 (2 * k + 1) (by omega) m (by omega)
    ⟨s, hs, fun i hi1 hi2 => hpre i hi1 (by omega), hsodd⟩

/-- Finite bound on indices where an injective function takes values `<= m`. -/
private theorem exists_bound_of_inj (a : Nat → Nat)
    (hinj : ∀ i, 1 ≤ i → ∀ j, 1 ≤ j → a i = a j → i = j) (m : Nat) :
    ∃ N, ∀ i, N < i → m < a i := by
  induction m with
  | zero =>
    by_cases h : ∃ i, 1 ≤ i ∧ a i = 0
    · rcases h with ⟨i0, hi0, ha0⟩
      refine ⟨i0, fun i hi => ?_⟩
      by_cases hz : a i = 0
      · have := hinj i (by omega) i0 hi0 (hz.trans ha0.symm); omega
      · omega
    · refine ⟨1, fun i hi => ?_⟩
      by_cases hz : a i = 0
      · exact absurd ⟨i, by omega, hz⟩ h
      · omega
  | succ m ih =>
    rcases ih with ⟨N, hN⟩
    by_cases h : ∃ i, 1 ≤ i ∧ a i = m + 1
    · rcases h with ⟨i0, hi0, ha0⟩
      refine ⟨max N i0, fun i hi => ?_⟩
      have hgt : m < a i := hN i (by omega)
      by_cases heq : a i = m + 1
      · have := hinj i (by omega) i0 hi0 (heq.trans ha0.symm); omega
      · omega
    · refine ⟨N, fun i hi => ?_⟩
      have hgt : m < a i := hN i hi
      by_cases heq : a i = m + 1
      · exact absurd ⟨i, by omega, heq⟩ h
      · omega

/-- If every `j` with `1 <= j < m` appears in `a`, then there is a single bound `M`
such that every `j` with `1 <= j < m` appears at some index `1 <= i <= M`. -/
private theorem exists_prefix_covering (a : Nat → Nat) (m : Nat)
    (hcov : ∀ j, 1 ≤ j → j < m → ∃ i, 1 ≤ i ∧ a i = j) :
    ∃ M, ∀ j, 1 ≤ j → j < m → ∃ i, 1 ≤ i ∧ i ≤ M ∧ a i = j := by
  induction m with
  | zero => exact ⟨0, fun j _ hj => by omega⟩
  | succ m ih =>
    rcases ih (fun j hj1 hj2 => hcov j hj1 (by omega)) with ⟨M, hM⟩
    by_cases hm0 : m = 0
    · subst hm0; exact ⟨0, fun j hj1 hj2 => by omega⟩
    · rcases hcov m (by omega) (by omega) with ⟨im, him1, haim⟩
      refine ⟨max M im, fun j hj1 hj2 => ?_⟩
      by_cases hjeq : j = m
      · subst hjeq; exact ⟨im, him1, Nat.le_max_right _ _, haim⟩
      · rcases hM j hj1 (by omega) with ⟨ij, hij1, hij2, haij⟩
        exact ⟨ij, hij1, Nat.le_trans hij2 (Nat.le_max_left _ _), haij⟩

/-- **Theorem 5 (`missing_forces_peak_not_coprime`):**
If `a` satisfies `IsLexEarliest a` and `m >= 1` is the **least** positive integer
never appearing in `a`, then `2 ≤ m` and there exists `N >= 1` such that for ALL
`k >= N`, **`m < a (2 * k) ∧ 1 < Nat.gcd (a (2 * k)) m`**. -/
theorem missing_forces_peak_not_coprime (a : Nat → Nat) (ha : IsLexEarliest a)
    (m : Nat) (hm : 1 ≤ m)
    (hmiss : ∀ i, 1 ≤ i → a i ≠ m)
    (hleast : ∀ j, 1 ≤ j → j < m → ∃ i, 1 ≤ i ∧ a i = j) :
    2 ≤ m ∧ ∃ N, 1 ≤ N ∧ ∀ k, N ≤ k → m < a (2 * k) ∧ 1 < Nat.gcd (a (2 * k)) m := by
  have hm2 : 2 ≤ m := by
    by_cases h1 : m = 1
    · subst h1
      exact absurd (first_term_eq_one a ha) (hmiss 1 (by omega))
    · omega
  rcases exists_prefix_covering a m hleast with ⟨M, hM⟩
  rcases exists_bound_of_inj a ha.1.2.1 m with ⟨B, hB⟩
  refine ⟨hm2, max (max M B) 1, Nat.le_max_right _ _, fun k hk => ?_⟩
  have hpeak_gt : m < a (2 * k) := hB (2 * k) (by omega)
  have hgcd_pos : 0 < Nat.gcd (a (2 * k)) m :=
    Nat.pos_of_ne_zero (fun h0 => by
      have := Nat.gcd_eq_zero_iff.mp h0; omega)
  have hne1 : Nat.gcd (a (2 * k)) m ≠ 1 := by
    intro hcop
    have hle : a (2 * k + 1) ≤ m :=
      valley_le_unused_coprime a ha k m (by omega) hm
        (fun i hi1 _ => hmiss i hi1) hpeak_gt hcop
    have hpos : 1 ≤ a (2 * k + 1) := ha.1.1 (2 * k + 1) (by omega)
    by_cases heq : a (2 * k + 1) = m
    · exact hmiss (2 * k + 1) (by omega) heq
    · rcases hM (a (2 * k + 1)) hpos (by omega) with ⟨j, hj1, hj2, haj⟩
      have := ha.1.2.1 j hj1 (2 * k + 1) (by omega) haj
      omega
  exact ⟨hpeak_gt, by omega⟩

/-- **Theorem 6 (`missing_prime_forces_peaks_divisible`):**
If a prime `p` is the least positive integer missing from `a`, then there exists
`N >= 1` such that for ALL `k >= N`, **`p ∣ a (2 * k) ∧ ¬ (p ∣ a (2 * k + 1))`**. -/
theorem missing_prime_forces_peaks_divisible (a : Nat → Nat) (ha : IsLexEarliest a)
    (p : Nat) (hp : IsPrime p)
    (hmiss : ∀ i, 1 ≤ i → a i ≠ p)
    (hleast : ∀ j, 1 ≤ j → j < p → ∃ i, 1 ≤ i ∧ a i = j) :
    ∃ N, 1 ≤ N ∧ ∀ k, N ≤ k → p ∣ a (2 * k) ∧ ¬ (p ∣ a (2 * k + 1)) := by
  rcases missing_forces_peak_not_coprime a ha p (by have := hp.1; omega) hmiss hleast with
    ⟨_, N, hN1, hN⟩
  refine ⟨N, hN1, fun k hk => ?_⟩
  have hgt : 1 < Nat.gcd (a (2 * k)) p := (hN k hk).2
  have hdvd_p : Nat.gcd (a (2 * k)) p ∣ p := Nat.gcd_dvd_right _ _
  have hpeq : Nat.gcd (a (2 * k)) p = p := by
    cases hp.2 _ hdvd_p with
    | inl h1 => omega
    | inr h2 => exact h2
  have hp_dvd_peak : p ∣ a (2 * k) := by
    rw [← hpeq]; exact Nat.gcd_dvd_left _ _
  have hp_ndvd_valley : ¬ (p ∣ a (2 * k + 1)) := by
    intro hdv
    have hd : p ∣ Nat.gcd (a (2 * k)) (a (2 * k + 1)) := Nat.dvd_gcd hp_dvd_peak hdv
    rw [ha.1.2.2.1 (2 * k) (by omega)] at hd
    have := Nat.le_of_dvd (by omega) hd
    have := hp.1; omega
  exact ⟨hp_dvd_peak, hp_ndvd_valley⟩

/-! ## Kernel-verified 16-term prefix -/

def prefix16 : List Nat :=
  [1, 3, 2, 5, 4, 7, 6, 11, 8, 13, 9, 16, 15, 17, 10, 19]

def checkPrefixValid (xs : List Nat) : Bool :=
  let len := xs.length
  let pos := xs.all (fun x => 0 < x)
  let nodup := xs.Nodup
  let cop := (List.range (len - 1)).all (fun i =>
    Nat.gcd (xs.getD i 0) (xs.getD (i + 1) 0) == 1)
  let peaks := (List.range (len / 2)).all (fun k =>
    let p := xs.getD (2 * k + 1) 0
    let l := xs.getD (2 * k) 0
    let rOk := if 2 * k + 2 < len then xs.getD (2 * k + 2) 0 < p else true
    (l < p) && rOk)
  pos && decide nodup && cop && peaks

theorem prefix_16_ok : checkPrefixValid prefix16 = true := by decide

end OeisA387232
