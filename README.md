# The Exact Finite-Sample Lattice Step of Centered Discrete Total Variation

Lean 4 (`leanprover/lean4:v4.35.0-rc2`) formalization and companion paper resolving all three parts
of Section 6, Problem 1 (p. 21) of Nikola Banic and Neven Elezovic, *The exact null distribution of
the discrete total variation* ([arXiv:2611.41657](https://arxiv.org/abs/2611.41657), November 30,
2026).

## Overview

For a positive integer profile `q = (q_0, ..., q_{n-1})` with total weight `L = sum_i q_i`, rational
null distribution `r_i = q_i / L`, and sample size `N`, the integer-scaled centered discrete total
variation on the multinomial histogram simplex `Sigma_{n, N}` is

```text
V_{q, N}(x) = sum_{j = 0}^{n - 2} |L * (x_{j + 1} - x_j) - N * (q_{j + 1} - q_j)| = L * d_r(x).
```

With `Delta(q) = gcd_j |q_{j + 1} - q_j|` and asymptotic step `s(q, N) = gcd(L, 2 * N * Delta(q))`,
every finite-sample lattice step `H(q, N) = gcd_{u, v in Supp(q, N)} |u - v|` is a multiple of
`s(q, N)`. Theorem 3.1(c) of `arXiv:2611.41657v1` proves `H(q, N) = s(q, N)` for
`N >= (4 * n - 2) * L / min_i q_i` when `n >= 3` and `q` is primitive, and Section 6, Problem 1 asks
whether a universal threshold `min_i N * r_i >= c` (with `N >= 3`) already suffices, what the sharp
constant is, and how the finite-sample exceptions behave across dimensions `n >= 3`.

We evaluate `H(q, N)` in closed form for every `n >= 3`, every positive profile `q`, and every
`N >= 3`, prove that the exact per-dimension expected-count cutoff is `c_*(n) = 1 / n`, and show
that the sharp universal constant is `c_* = 1 / 3`, reducing the onset bound to
`N_*(q) <= max(3, ceil(L / (n * min_i q_i)))`. Problems 2--5 of Section 6 of `arXiv:2611.41657v1`
remain open and are noted in Remark 1.7 of the companion paper.

## Formalized Results

All `13` public definitions, `15` exported theorems, and `59` private supporting declarations live
in `Arxiv261141657.lean` (`3,780` lines):

- [`Arxiv261141657.scaledDTV_eq_profileSum_mul_centeredDTV`](Arxiv261141657.lean#L294),
  [`Arxiv261141657.asymptoticLatticeStep_eq_gcd`](Arxiv261141657.lean#L321), and
  [`Arxiv261141657.asymptoticLatticeStep_dvd_actualLatticeStep`](Arxiv261141657.lean#L389): real
  scaling `V_{q, N}(x) = L * d_r(x)`, unified formula `s(q, N) = gcd(L, 2 * N * Delta(q)) > 0`, and
  universal divisibility `s(q, N) | H(q, N)`.
- [`Arxiv261141657.actualLatticeStep_eq_three`](Arxiv261141657.lean#L1326) and
  [`Arxiv261141657.actualLatticeStep_eq_of_four_le`](Arxiv261141657.lean#L2588): exact three-regime
  closed form for `n = 3` (including the asymmetric intermediate window with `H in {s, 3 * s}`) and
  unconditional `H | L`, interior-spike uniqueness, and closed form `gcd(L, 2 * N * d_j(q))` for all
  `n >= 4` and `N >= 3`.
- [`Arxiv261141657.isExceptionalPair_iff_three`](Arxiv261141657.lean#L2759) and
  [`Arxiv261141657.isExceptionalPair_iff_of_four_le`](Arxiv261141657.lean#L2819): necessary and
  sufficient conditions for `s(q, N) < H(q, N)` when `n = 3` and when `n >= 4`.
- [`Arxiv261141657.actualLatticeStep_eq_of_inv_dim_le`](Arxiv261141657.lean#L2886),
  [`Arxiv261141657.banic_elezovic_family_three`](Arxiv261141657.lean#L2932), and
  [`Arxiv261141657.exists_exceptional_gt_of_lt_inv_dim`](Arxiv261141657.lean#L3208): sufficiency of
  `min_i N * r_i >= 1 / n`, exact evaluation `H = 3 * gcd(4, N - 1)` with `H / s in {3, 6}` on
  `q = (1, 3 * N - 1, 1)`, and optimality of `c_*(n) = 1 / n` for every `n >= 3` (with `H = 2 * s`
  witnesses for all `n >= 4`).
- [`Arxiv261141657.actualLatticeStep_eq_of_one_third_le`](Arxiv261141657.lean#L3278),
  [`Arxiv261141657.not_universal_of_lt_one_third`](Arxiv261141657.lean#L3288), and
  [`Arxiv261141657.main`](Arxiv261141657.lean#L3767): sharp universal cutoff `c_* = 1 / 3` and
  affirmative solution of Section 6, Problem 1.
- [`Arxiv261141657.onsetThreshold_spec`](Arxiv261141657.lean#L3310) and
  [`Arxiv261141657.boundary_and_coincidence_examples`](Arxiv261141657.lean#L3523): exact onset
  threshold `N_*(q) <= max(3, ceil(L / (n * q_min)))` and verification of `(1, 8, 1)`,
  `(1, 13, 1, 1)`, `(1, 1, 12, 1, 1)`, `(1, 12, 1, 1, 1)`, `(1, 2, 1)` at `N = 1, 2`, and the
  interior-dominant coincidence `(1, 25, 1)` with `N_* = 2`.

## Repository Layout

- `Arxiv261141657.lean` -- complete Lean 4 definitions and proofs (zero `sorry`, standard axioms
  `propext`, `Quot.sound`, and `Classical.choice`).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement specification, solution entry
  point, and Comparator configuration (`15` exported theorems).
- `paper/arxiv_2611_41657.tex`, `paper/arxiv_2611_41657.pdf` -- `22`-page companion paper in AMS
  format.
- `formalization.yaml` -- Palomar `v0.4` metadata and 1-to-1 declaration alignment.

## Build and Verification

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py Arxiv261141657.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Released under the Apache License 2.0 (see `LICENSE`).

## Registry

Prepared for submission via https://submit.palomar-registry.org/.
