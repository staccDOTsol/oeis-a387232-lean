> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# OEIS A387232 (Lean 4.37.1)

Standalone, zero-import Lean `4.37.1` formalization targeting `google-deepmind/formal-conjectures#12847` (OEIS A387232: lexicographically earliest up-down coprime sequence).

Author: [@staccoverflow](https://x.com/staccoverflow)

## Contents

- `OEISA387232.lean` (`566` lines, `24,736` bytes, SHA256 `c9ec1fda37357e9346a1d0802176339765ebc421eedb879279d60ded89cd680a`)
  - Zero imports (no Mathlib, no Std)
  - Zero `sorry`, zero `native_decide`, zero errors, zero warnings under `-DautoImplicit=false`

## Proved Theorems

1. `OeisA387232.euclid_exists_prime_gt`: Self-contained Euclid infinitude of primes (`∀ n, ∃ p, n < p ∧ IsPrime p`).
   Axioms: `[propext, Classical.choice, Quot.sound]`.
2. `OeisA387232.extend_from_odd`: Any valid sequence prefix `a 1..a (2 * k)` together with an unused `m >= 1` satisfying `m < a (2 * k)` and `Nat.gcd (a (2 * k)) m = 1` extends to an infinite `ValidSeq s` with `s (2 * k + 1) = m` using strictly increasing primes above the prefix maximum.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
3. `OeisA387232.first_term_eq_one`: For every `a` satisfying `IsLexEarliest a`, `a 1 = 1`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
4. `OeisA387232.valley_le_unused_coprime`: For every `a` satisfying `IsLexEarliest a`, `k >= 1`, and unused `m >= 1` with `m < a (2 * k)` and `Nat.gcd (a (2 * k)) m = 1`, `a (2 * k + 1) <= m`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
5. `OeisA387232.missing_forces_peak_not_coprime`: If `m >= 1` is the least positive integer never appearing in `a`, then `2 <= m` and there exists `N >= 1` such that for all `k >= N`, `m < a (2 * k) ∧ 1 < Nat.gcd (a (2 * k)) m`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
6. `OeisA387232.missing_prime_forces_peaks_divisible`: If a prime `p` is the least positive integer missing from `a`, then there exists `N >= 1` such that for all `k >= N`, `p ∣ a (2 * k) ∧ ¬ (p ∣ a (2 * k + 1))`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
7. `OeisA387232.prefix_16_ok`: Kernel-verified finite prefix check for `[1, 3, 2, 5, 4, 7, 6, 11, 8, 13, 9, 16, 15, 17, 10, 19]`.
   Axioms: `[propext, Classical.choice]`.

## Docstring Note

The `.lean` file is kept byte-for-byte identical to the audited build. Line 31/33 mentions `0` axioms for `prefix_16_ok`; its actual axiom list is `[propext, Classical.choice]`.

## Honest Scope

This formalization proves universal prime extendability, `a 1 = 1`, the greedy valley bound, exact peak-gcd and peak-divisibility obstructions for any least missing integer (and any least missing prime), and a kernel-verified 16-term prefix. Full surjectivity of OEIS A387232 onto `N >= 1` remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA387232.lean
shasum -a 256 -c SHA256SUMS.txt
```
