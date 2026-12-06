module
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.GCD

/-!
# The Exact Finite-Sample Lattice Step of Centered Discrete Total Variation

Complete unconditional resolution of Open Problem 1 (Section 6, p. 21) of Nikola Banic and Neven
Elezovic, "The exact null distribution of the discrete total variation" (arXiv:2611.41657,
2026). For every number of cells `n >= 3`, every primitive positive integer profile
`q = (q_0, ..., q_{n - 1})` with total `L = sum_i q_i`, rational null `r_i = q_i / L`, and
consecutive differences `delta_j = q_{j + 1} - q_j`, and every sample size `N >= 3`:

1. We prove that the support of the scaled centered discrete total variation
   `V(x) = sum_{j < n - 1} |L * (x_{j + 1} - x_j) - N * delta_j|` on the multinomial simplex
   `{x : Fin n -> Nat | sum_i x_i = N}` always contains at least two elements, and we establish an
   exact closed-form formula for its true support-lattice step `H(q, N)`: a three-regime interior
   dominance formula for `n = 3` and a two-regime unique-interior-spike formula for all `n >= 4`,
   where `H(q, N)` divides `L` unconditionally.
2. We derive an exact necessary and sufficient arithmetic characterization of all exceptional pairs
   `(q, N)` with `s(q, N) < H(q, N)` for `n >= 3` and `N >= 3`, together with the exact
   specification
   and sharp interior-margin upper bound for the minimal threshold `N_*(q)` above which
   `H(q, N) = s(q, N)` holds for all `N >= N_*(q)` (improving Theorem 3.1(c)'s bound
   `N_0 = (4 * n - 2) * L / min_i q_i` by a factor of order `n^2`).
3. We prove the exact per-dimension sharp cutoff `c_*(n) = 1 / n` for every `n >= 3`: the condition
   `N * min_i r_i >= 1 / n` forces `H(q, N) = s(q, N)`, whereas for every `c < 1 / n` infinitely
   many
   primitive positive profiles and sample sizes `N >= 3` satisfy `N * min_i r_i > c` and
   `s(q, N) < H(q, N)`. Taking the supremum over `n >= 3` yields the exact universal sharp constant
   `c_* = 1 / 3`, answering Banic and Elezovic's absolute-constant question affirmatively and
   proving
   that their empirical `1 / 3` threshold is globally optimal.
-/
@[expose] public section

namespace Arxiv261141657

/-- A primitive positive integer profile `q : Fin n -> Nat`: every coordinate is strictly positive
and the greatest common divisor of all coordinates equals `1`. -/
def IsPrimitivePosProfile {n : ℕ} (q : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, 0 < q i) ∧ Finset.univ.gcd q = 1

/-- The common denominator `L = sum_i q_i` of the rational null `r_i = q_i / L`. -/
def profileSum {n : ℕ} (q : Fin n → ℕ) : ℕ :=
  Finset.univ.sum q

/-- The greatest common divisor of `|q_{j + 1} - q_j|` over `0 <= j < n - 1` (equal to `0` when all
consecutive differences vanish, matching Theorem 3.1 of Banic and Elezovic). -/
def edgeDiffGcd {n : ℕ} (q : Fin n → ℕ) : ℕ :=
  (Finset.univ : Finset (Fin (n - 1))).gcd fun j =>
    ((q ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
      (q ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : ℤ)).natAbs

/-- The base divisor `g = gcd(L, N * gcd_j |delta_j|)` of Theorem 3.1. -/
def latticeBaseGcd {n : ℕ} (q : Fin n → ℕ) (N : ℕ) : ℕ :=
  Nat.gcd (profileSum q) (N * edgeDiffGcd q)

/-- The asymptotic lattice step `s` of Theorem 3.1(c): `g` when `L / g` is odd, and `2 * g` when
`L / g` is even. -/
def asymptoticLatticeStep {n : ℕ} (q : Fin n → ℕ) (N : ℕ) : ℕ :=
  if (profileSum q / latticeBaseGcd q N) % 2 = 1 then
    latticeBaseGcd q N
  else
    2 * latticeBaseGcd q N

/-- The finite multinomial support `{x : Fin n -> Nat | sum_i x_i = N}` of `n`-cell histograms of
sample size `N` under a strictly positive null. -/
def histogramSimplex (n N : ℕ) : Finset (Fin n → ℕ) :=
  (((Finset.univ : Finset (Fin n → Fin (N + 1))).image fun f i => (f i).1).filter
    fun x => Finset.univ.sum x = N)

/-- The scaled centered discrete total variation
`V(x) = L * d_r(x) = sum_{j < n - 1} |L * (x_{j + 1} - x_j) - N * (q_{j + 1} - q_j)|`. -/
def scaledDTV {n : ℕ} (q : Fin n → ℕ) (N : ℕ) (x : Fin n → ℕ) : ℕ :=
  (Finset.univ : Finset (Fin (n - 1))).sum fun j =>
    ((profileSum q : ℤ) *
        ((x ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
          (x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : ℤ)) -
      (N : ℤ) *
        ((q ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
          (q ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : ℤ))).natAbs

/-- The exact support `{V(x) : x in histogramSimplex n N}` of the scaled centered discrete total
variation `V`. -/
def scaledDTVSupport {n : ℕ} (q : Fin n → ℕ) (N : ℕ) : Finset ℕ :=
  (histogramSimplex n N).image (scaledDTV q N)

/-- The true support-lattice step `H` (actual span) of `V`: the greatest common divisor of all
pairwise absolute differences `|u - v|` for `u, v` in the support of `V`. -/
def actualLatticeStep {n : ℕ} (q : Fin n → ℕ) (N : ℕ) : ℕ :=
  (scaledDTVSupport q N).gcd fun u =>
    (scaledDTVSupport q N).gcd fun v => ((u : ℤ) - (v : ℤ)).natAbs

/-- Two-sided strict interior dominance at an interior cell `j` (`0 < j < n - 1`): both adjacent
drops `q_j - q_{j - 1}` and `q_j - q_{j + 1}` strictly exceed `(N - 1) * L / N`. -/
def IsInteriorSpike {n : ℕ} (q : Fin n → ℕ) (N : ℕ) (j : Fin n) : Prop :=
  0 < j.1 ∧
    ∃ h : j.1 + 1 < n,
      (N - 1) * profileSum q + N * q ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩ <
          N * q j ∧
        (N - 1) * profileSum q + N * q ⟨j.1 + 1, h⟩ < N * q j

/-- The collapsed edge-difference divisor `d_j(q)` at an interior cell `j`, replacing the two
separate differences `delta_{j - 1}` and `delta_j` with their difference
`delta_{j - 1} - delta_j = 2 * q_j - q_{j - 1} - q_{j + 1}` while retaining all other `delta_i`. -/
def collapsedEdgeDiffGcd {n : ℕ} (q : Fin n → ℕ) (j : Fin n) : ℕ :=
  Nat.gcd
    ((2 * (q j : ℤ) -
        (q ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩ : ℤ) -
        (q ⟨(j.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2)⟩ : ℤ)).natAbs)
    (((Finset.univ : Finset (Fin (n - 1))).filter fun i => i.1 + 1 ≠ j.1 ∧ i.1 ≠ j.1).gcd
      fun i =>
        ((q ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ : ℤ) -
          (q ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ : ℤ)).natAbs)

/-- The closed-form three-cell lattice step for a profile `q : Fin 3 -> Nat` and sample size
`N >= 3`, written in terms of `a = min(q_0, q_2)`, `c = max(q_0, q_2)`, and `L = profileSum q`. -/
def closedFormStepThree (q : Fin 3 → ℕ) (N : ℕ) : ℕ :=
  if (N - 1) * profileSum q + N * max (q 0) (q 2) < N * q 1 then
    3 * Nat.gcd (profileSum q) (2 * N * (min (q 0) (q 2) + max (q 0) (q 2)))
  else if (N - 1) * profileSum q + N * min (q 0) (q 2) < N * q 1 ∧
      (N - 2) * profileSum q + N * max (q 0) (q 2) < N * q 1 then
    Nat.gcd (3 * profileSum q)
      (Nat.gcd (6 * N * (min (q 0) (q 2) + max (q 0) (q 2)))
        (2 * ((N - 1) * profileSum q + N * max (q 0) (q 2) - N * q 1)))
  else
    asymptoticLatticeStep q N

/-- The minimal threshold `N_*(q) >= 1` of Section 6, Problem 1 (p. 21): the least positive integer
`M` such that for every `N >= M` the support of `V` has at least two elements and its actual span
`H(q, N)` equals the asymptotic step `s(q, N)`. -/
noncomputable def onsetThreshold {n : ℕ} (q : Fin n → ℕ) : ℕ :=
  sInf {M : ℕ | 1 ≤ M ∧
    ∀ N : ℕ, M ≤ N →
      2 ≤ (scaledDTVSupport q N).card ∧ actualLatticeStep q N = asymptoticLatticeStep q N}

/-! ### Basic properties of the simplex, centered edges, and the difference lattice -/

private lemma dvd_eq {d x y : ℤ} (h : d ∣ x) (heq : x = y) : d ∣ y :=
  heq ▸ h

private lemma profileSum_pos {n : ℕ} (hn : 1 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ i : Fin n, 0 < q i) : 0 < profileSum q := by
  let i0 : Fin n := ⟨0, by omega⟩
  exact lt_of_lt_of_le (hq i0) (Finset.single_le_sum (fun i _ => Nat.zero_le (q i))
    (Finset.mem_univ i0))

private lemma le_profileSum {n : ℕ} (q : Fin n → ℕ) (i : Fin n) : q i ≤ profileSum q :=
  Finset.single_le_sum (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ i)

private lemma add_le_profileSum {n : ℕ} (q : Fin n → ℕ) {i j : Fin n} (hij : i ≠ j) :
    q i + q j ≤ profileSum q := by
  have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => Nat.zero_le (q k))
  rwa [Finset.sum_pair hij] at hsum

private lemma add_lt_profileSum {n : ℕ} (hn : 3 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ k : Fin n, 0 < q k) {i j : Fin n} (hij : i ≠ j) :
    q i + q j < profileSum q := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := by
      intro x _
      rcases eq_or_ne x i with rfl | hxi
      · exact Finset.mem_insert_self x {j}
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (h x hxi))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hij] at hcard
    omega
  have hsub : ({i, j, k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => Nat.zero_le (q m))
  have h1 : i ∉ ({j, k} : Finset (Fin n)) := by
    simp [hij, hki.symm]
  have h2 : j ∉ ({k} : Finset (Fin n)) := by
    simp [hkj.symm]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton] at hsum
  have hkpos := hq k
  have hsum' : q i + (q j + q k) ≤ profileSum q := hsum
  omega

private lemma mem_histogramSimplex_iff {n N : ℕ} {x : Fin n → ℕ} :
    x ∈ histogramSimplex n N ↔ Finset.univ.sum x = N := by
  simp only [histogramSimplex, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨⟨fun i => ⟨x i, Nat.lt_succ_of_le ?_⟩, rfl⟩, hsum⟩
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)

private def edgeInt {n : ℕ} (q : Fin n → ℕ) (N : ℕ) (x : Fin n → ℕ) (j : Fin (n - 1)) : ℤ :=
  (profileSum q : ℤ) *
      ((x ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
        (x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : ℤ)) -
    (N : ℤ) *
      ((q ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
        (q ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : ℤ))

private def deltaInt {n : ℕ} (q : Fin n → ℕ) (j : Fin (n - 1)) : ℤ :=
  (q ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
    (q ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : ℤ)

private lemma edgeInt_eq {n : ℕ} (q : Fin n → ℕ) (N : ℕ) (x : Fin n → ℕ) (j : Fin (n - 1)) :
    edgeInt q N x j =
      (profileSum q : ℤ) *
          ((x ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
            (x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : ℤ)) -
        (N : ℤ) * deltaInt q j :=
  rfl

private lemma scaledDTV_cast_int {n : ℕ} (q : Fin n → ℕ) (N : ℕ) (x : Fin n → ℕ) :
    (scaledDTV q N x : ℤ) =
      (Finset.univ : Finset (Fin (n - 1))).sum fun j => |edgeInt q N x j| := by
  unfold scaledDTV edgeInt
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => Int.natCast_natAbs _

private lemma deltaInt_abs_lt {n : ℕ} (hn : 3 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ i : Fin n, 0 < q i) (j : Fin (n - 1)) :
    |deltaInt q j| < (profileSum q : ℤ) := by
  have hi := le_profileSum q ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩
  have hi1 := le_profileSum q ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
  have hpi := hq ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩
  have hpi1 := hq ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
  have _ := hn
  rw [abs_lt]
  dsimp only [deltaInt]
  omega

private lemma dvd_actualLatticeStep_iff {n : ℕ} (q : Fin n → ℕ) (N d : ℕ) :
    d ∣ actualLatticeStep q N ↔
      ∀ u ∈ scaledDTVSupport q N, ∀ v ∈ scaledDTVSupport q N,
        (d : ℤ) ∣ ((u : ℤ) - (v : ℤ)) := by
  simp only [actualLatticeStep, Finset.dvd_gcd_iff, Int.natCast_dvd]

private lemma dvd_actualLatticeStep_iff_simplex {n : ℕ} (q : Fin n → ℕ) (N d : ℕ) :
    d ∣ actualLatticeStep q N ↔
      ∀ x ∈ histogramSimplex n N, ∀ y ∈ histogramSimplex n N,
        (d : ℤ) ∣ ((scaledDTV q N x : ℤ) - (scaledDTV q N y : ℤ)) := by
  rw [dvd_actualLatticeStep_iff]
  simp only [scaledDTVSupport, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

private lemma actualLatticeStep_dvd_sub {n : ℕ} (q : Fin n → ℕ) (N : ℕ)
    {x y : Fin n → ℕ} (hx : Finset.univ.sum x = N) (hy : Finset.univ.sum y = N) :
    (actualLatticeStep q N : ℤ) ∣ ((scaledDTV q N x : ℤ) - (scaledDTV q N y : ℤ)) :=
  (dvd_actualLatticeStep_iff_simplex q N (actualLatticeStep q N)).mp dvd_rfl
    x (mem_histogramSimplex_iff.mpr hx) y (mem_histogramSimplex_iff.mpr hy)

private lemma dvd_actualLatticeStep_of_modEq {n : ℕ} (q : Fin n → ℕ) (N d : ℕ) (c : ℤ)
    (h : ∀ x : Fin n → ℕ, Finset.univ.sum x = N → (d : ℤ) ∣ ((scaledDTV q N x : ℤ) - c)) :
    d ∣ actualLatticeStep q N := by
  rw [dvd_actualLatticeStep_iff_simplex]
  intro x hx y hy
  have h1 := h x (mem_histogramSimplex_iff.mp hx)
  have h2 := h y (mem_histogramSimplex_iff.mp hy)
  have heq : (scaledDTV q N x : ℤ) - (scaledDTV q N y : ℤ) =
      ((scaledDTV q N x : ℤ) - c) - ((scaledDTV q N y : ℤ) - c) := by ring
  rw [heq]
  exact dvd_sub h1 h2

private lemma actualLatticeStep_pos_iff {n : ℕ} (q : Fin n → ℕ) (N : ℕ) :
    0 < actualLatticeStep q N ↔ 2 ≤ (scaledDTVSupport q N).card := by
  constructor
  · intro hpos
    by_contra hlt
    have hle : (scaledDTVSupport q N).card ≤ 1 := by omega
    have hzero : actualLatticeStep q N = 0 := by
      refine Nat.eq_zero_of_zero_dvd ?_
      rw [dvd_actualLatticeStep_iff]
      intro u hu v hv
      have huv : u = v := Finset.card_le_one.mp hle u hu v hv
      simp [huv]
    omega
  · intro hcard
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (scaledDTVSupport q N).card)
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hdvd := (dvd_actualLatticeStep_iff q N (actualLatticeStep q N)).mp dvd_rfl u hu v hv
    rw [h0, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at hdvd
    exact huv (Int.ofNat.inj hdvd)

/-- Identity `V(x) = L * d_r(x)` connecting the integer-valued `scaledDTV` with the centered
discrete total variation `d_r(x) = sum_{j < n - 1} |x_{j + 1} - x_j - N * (r_{j + 1} - r_j)|` under
the rational null `r_i = q_i / L`. -/
theorem scaledDTV_eq_profileSum_mul_centeredDTV {n : ℕ} (hn : 1 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ i : Fin n, 0 < q i) (N : ℕ) (x : Fin n → ℕ) :
    (scaledDTV q N x : ℝ) =
      (profileSum q : ℝ) *
        (Finset.univ : Finset (Fin (n - 1))).sum fun j =>
          |(x ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℝ) -
            (x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : ℝ) -
            (N : ℝ) *
              ((q ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℝ) / (profileSum q : ℝ) -
                (q ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : ℝ) /
                  (profileSum q : ℝ))| := by
  have hLpos : (0 : ℝ) < (profileSum q : ℝ) := Nat.cast_pos.mpr (profileSum_pos hn hq)
  have hLne : (profileSum q : ℝ) ≠ 0 := ne_of_gt hLpos
  rw [Finset.mul_sum]
  simp only [scaledDTV, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcast : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |((z : ℤ) : ℝ)| := fun z => by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hcast, ← abs_of_pos hLpos, ← abs_mul]
  congr 1
  rw [abs_of_pos hLpos, ← sub_div, mul_sub (profileSum q : ℝ),
    mul_left_comm (profileSum q : ℝ) (N : ℝ), mul_div_cancel₀ _ hLne]
  push_cast
  ring

/-- Equivalent single-gcd representation `s(q, N) = gcd(L, 2 * N * gcd_j |delta_j|)` of the
asymptotic lattice step of Theorem 3.1(c), together with strict positivity for positive profiles. -/
theorem asymptoticLatticeStep_eq_gcd {n : ℕ} (hn : 1 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ i : Fin n, 0 < q i) (N : ℕ) :
    asymptoticLatticeStep q N = Nat.gcd (profileSum q) (2 * N * edgeDiffGcd q) ∧
      0 < asymptoticLatticeStep q N := by
  have hL : 0 < profileSum q := profileSum_pos hn hq
  set L := profileSum q
  set M := N * edgeDiffGcd q
  set g := Nat.gcd L M
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left M hL
  have hgdL : g ∣ L := Nat.gcd_dvd_left L M
  have hgdM : g ∣ M := Nat.gcd_dvd_right L M
  obtain ⟨L', hL'⟩ := hgdL
  obtain ⟨M', hM'⟩ := hgdM
  have hcop : Nat.Coprime L' M' := by
    have hg1 : g * Nat.gcd L' M' = g * 1 := by
      rw [mul_one, ← Nat.gcd_mul_left, ← hL', ← hM']
    exact Nat.eq_of_mul_eq_mul_left hgpos hg1
  have hgcd2 : Nat.gcd L (2 * N * edgeDiffGcd q) = g * Nat.gcd L' 2 := by
    have h2M : 2 * N * edgeDiffGcd q = g * (2 * M') := by
      calc 2 * N * edgeDiffGcd q = 2 * M := by dsimp [M]; ring
        _ = g * (2 * M') := by rw [hM']; ring
    rw [h2M, hL', Nat.gcd_mul_left, mul_comm 2 M', hcop.symm.gcd_mul_left_cancel_right 2]
  have hdiv : L / g = L' := by
    rw [hL', Nat.mul_div_cancel_left L' hgpos]
  have heq : asymptoticLatticeStep q N = Nat.gcd L (2 * N * edgeDiffGcd q) := by
    change (if (L / g) % 2 = 1 then g else 2 * g) = Nat.gcd L (2 * N * edgeDiffGcd q)
    rw [hdiv, hgcd2]
    rcases Nat.mod_two_eq_zero_or_one L' with h0 | h1
    · rw [if_neg (by omega)]
      have h2d : 2 ∣ L' := Nat.dvd_of_mod_eq_zero h0
      rw [Nat.gcd_eq_right h2d, mul_comm]
    · rw [if_pos h1]
      have hcop2 : Nat.Coprime L' 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
      rw [hcop2.gcd_eq_one, mul_one]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Nat.gcd_pos_of_pos_left _ hL

private lemma int_sum_consecutive {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℤ) :
    (Finset.univ : Finset (Fin (n - 1))).sum
        (fun j =>
          f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ -
            f ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩) =
      f ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ - f ⟨0, hn⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero =>
      simp
  | succ k ih =>
      have hstep :
          (Finset.univ : Finset (Fin (k + 1))).sum
            (fun j : Fin (k + 1) =>
              f ⟨j.1 + 1, by omega⟩ - f ⟨j.1, by omega⟩) =
            f ⟨k + 1, by omega⟩ - f ⟨0, hn⟩ := by
        rw [Fin.sum_univ_castSucc]
        have hih :
            (Finset.univ : Finset (Fin k)).sum
              (fun j : Fin k => f ⟨j.1 + 1, by omega⟩ - f ⟨j.1, by omega⟩) =
              f ⟨k, by omega⟩ - f ⟨0, hn⟩ := ih (by omega) (fun i => f i.castSucc)
        dsimp only [Fin.val_castSucc, Fin.val_last]
        rw [hih]
        ring
      exact hstep

/-- Universal inclusion of Theorem 3.1(c) (pp. 10--11): the asymptotic lattice step `s(q, N)`
divides the actual lattice step `H(q, N)` for every `n >= 1`, every profile `q`, and every sample
size `N`. -/
theorem asymptoticLatticeStep_dvd_actualLatticeStep {n : ℕ} (hn : 1 ≤ n) (q : Fin n → ℕ)
    (N : ℕ) :
    asymptoticLatticeStep q N ∣ actualLatticeStep q N := by
  set L := profileSum q
  set g := latticeBaseGcd q N
  have hgL : (g : ℤ) ∣ (L : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hgN : ∀ j : Fin (n - 1), (g : ℤ) ∣ (N : ℤ) * deltaInt q j := by
    intro j
    have hdj : edgeDiffGcd q ∣ (deltaInt q j).natAbs :=
      Finset.gcd_dvd (Finset.mem_univ j)
    have h1 : g ∣ N * (deltaInt q j).natAbs :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.mul_dvd_mul_left N hdj)
    rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast]
    exact h1
  have hgedge : ∀ x : Fin n → ℕ, ∀ j : Fin (n - 1), (g : ℤ) ∣ edgeInt q N x j := by
    intro x j
    exact dvd_sub (dvd_mul_of_dvd_left hgL _) (hgN j)
  have hgV : ∀ x : Fin n → ℕ, (g : ℤ) ∣ (scaledDTV q N x : ℤ) := by
    intro x
    rw [scaledDTV_cast_int]
    refine Finset.dvd_sum fun j _ => ?_
    rcases abs_choice (edgeInt q N x j) with h | h <;> rw [h]
    · exact hgedge x j
    · exact (hgedge x j).neg_right
  have hgH : g ∣ actualLatticeStep q N :=
    dvd_actualLatticeStep_of_modEq q N g 0 (fun x _ => by simpa using hgV x)
  dsimp only [asymptoticLatticeStep]
  change (if (L / g) % 2 = 1 then g else 2 * g) ∣ actualLatticeStep q N
  split_ifs with hodd
  · exact hgH
  · rcases eq_or_ne g 0 with hg0 | hgne
    · simpa [hg0] using hgH
    have h2div : 2 ∣ L / g := Nat.dvd_of_mod_eq_zero (by omega)
    have h2gL : (2 * (g : ℤ)) ∣ (L : ℤ) := by
      have hLg : g * (L / g) = L := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      obtain ⟨t, ht⟩ := h2div
      refine ⟨(t : ℤ), ?_⟩
      have : L = 2 * g * t := by
        calc L = g * (L / g) := hLg.symm
          _ = g * (2 * t) := by rw [ht]
          _ = 2 * g * t := by ring
      exact_mod_cast this
    have habs2 : ∀ z : ℤ, (g : ℤ) ∣ z → (2 * (g : ℤ)) ∣ (|z| - z) := by
      intro z ⟨k, hk⟩
      rcases le_total 0 z with hz | hz
      · simp [abs_of_nonneg hz]
      · refine ⟨-k, ?_⟩
        rw [abs_of_nonpos hz, hk]
        ring
    refine dvd_actualLatticeStep_of_modEq q N (2 * g)
        (-(N : ℤ) * ((q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℤ) - (q ⟨0, hn⟩ : ℤ))) ?_
    intro x _
    push_cast
    have hsum :
        (Finset.univ : Finset (Fin (n - 1))).sum (fun j => edgeInt q N x j) =
          (L : ℤ) * ((x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℤ) - (x ⟨0, hn⟩ : ℤ)) -
            (N : ℤ) * ((q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℤ) - (q ⟨0, hn⟩ : ℤ)) := by
      have hx_tel := int_sum_consecutive hn (fun i => (x i : ℤ))
      have hq_tel := int_sum_consecutive hn (fun i => (q i : ℤ))
      calc (Finset.univ : Finset (Fin (n - 1))).sum (fun j => edgeInt q N x j)
          = (L : ℤ) * (Finset.univ : Finset (Fin (n - 1))).sum
              (fun j => (x ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
                (x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : ℤ)) -
            (N : ℤ) * (Finset.univ : Finset (Fin (n - 1))).sum
              (fun j => (q ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
                (q ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : ℤ)) := by
            simp only [edgeInt_eq, deltaInt, Finset.sum_sub_distrib, ← Finset.mul_sum, L]
        _ = (L : ℤ) * ((x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℤ) - (x ⟨0, hn⟩ : ℤ)) -
            (N : ℤ) * ((q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℤ) - (q ⟨0, hn⟩ : ℤ)) := by
            rw [hx_tel, hq_tel]
    have hdecomp :
        (scaledDTV q N x : ℤ) -
            (-(N : ℤ) * ((q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℤ) - (q ⟨0, hn⟩ : ℤ))) =
          ((Finset.univ : Finset (Fin (n - 1))).sum
              fun j => |edgeInt q N x j| - edgeInt q N x j) +
            (L : ℤ) * ((x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℤ) - (x ⟨0, hn⟩ : ℤ)) := by
      rw [scaledDTV_cast_int, Finset.sum_sub_distrib, hsum]
      ring
    rw [hdecomp]
    exact dvd_add
      (Finset.dvd_sum fun j _ => habs2 _ (hgedge x j))
      (dvd_mul_of_dvd_left h2gL _)

private lemma eq_asymptoticLatticeStep_of_dvd {n : ℕ} (hn : 1 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ i : Fin n, 0 < q i) {N : ℕ}
    (hL : (actualLatticeStep q N : ℤ) ∣ (profileSum q : ℤ))
    (hd : ∀ j : Fin (n - 1), (actualLatticeStep q N : ℤ) ∣ 2 * (N : ℤ) * deltaInt q j) :
    actualLatticeStep q N = asymptoticLatticeStep q N := by
  have h1 : asymptoticLatticeStep q N ∣ actualLatticeStep q N :=
    asymptoticLatticeStep_dvd_actualLatticeStep hn q N
  have hLnat : actualLatticeStep q N ∣ profileSum q := Int.natCast_dvd_natCast.mp hL
  have hdnat : actualLatticeStep q N ∣ edgeDiffGcd q * (2 * N) := by
    have hall : ∀ j : Fin (n - 1),
        actualLatticeStep q N ∣ 2 * N * (deltaInt q j).natAbs := by
      intro j
      have h := Int.natCast_dvd.mp (hd j)
      rwa [Int.natAbs_mul, show (2 * (N : ℤ)).natAbs = 2 * N by omega] at h
    have hgcd : actualLatticeStep q N ∣
        (Finset.univ : Finset (Fin (n - 1))).gcd (fun j => 2 * N * (deltaInt q j).natAbs) :=
      Finset.dvd_gcd fun j _ => hall j
    rw [Finset.gcd_mul_left] at hgcd
    have hnorm : normalize (2 * N) = 2 * N := normalize_eq (2 * N)
    rw [hnorm, mul_comm] at hgcd
    exact hgcd
  have h2 : actualLatticeStep q N ∣ asymptoticLatticeStep q N := by
    rw [(asymptoticLatticeStep_eq_gcd hn hq N).1, mul_comm (2 * N) (edgeDiffGcd q)]
    exact Nat.dvd_gcd hLnat hdnat
  exact Nat.dvd_antisymm h2 h1

/-! ### Reversal invariance of `V`, `s`, and `H` -/

private def revVec {n : ℕ} (f : Fin n → ℕ) : Fin n → ℕ :=
  fun i => f i.rev

private lemma profileSum_revVec {n : ℕ} (q : Fin n → ℕ) :
    profileSum (revVec q) = profileSum q :=
  Fintype.sum_equiv Fin.revPerm (revVec q) q fun _ => rfl

private lemma edgeDiffGcd_revVec {n : ℕ} (q : Fin n → ℕ) :
    edgeDiffGcd (revVec q) = edgeDiffGcd q := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Finset.dvd_gcd fun j _ => ?_
    have hj' : n - 2 - j.1 < n - 1 := by omega
    have hd := Finset.gcd_dvd (f := fun i : Fin (n - 1) =>
      ((revVec q ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ : ℤ) -
        (revVec q ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ : ℤ)).natAbs)
      (Finset.mem_univ ⟨n - 2 - j.1, hj'⟩)
    have h1 : (⟨n - 2 - j.1 + 1, Nat.add_lt_of_lt_sub hj'⟩ : Fin n).rev =
        ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ := by
      ext; simp [Fin.rev]; omega
    have h2 : (⟨n - 2 - j.1, Nat.lt_of_lt_of_le hj' (Nat.sub_le n 1)⟩ : Fin n).rev =
        ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ := by
      ext; simp [Fin.rev]; omega
    dsimp only [revVec] at hd
    rw [h1, h2, ← Int.natAbs_neg, neg_sub] at hd
    exact hd
  · refine Finset.dvd_gcd fun j _ => ?_
    have hj' : n - 2 - j.1 < n - 1 := by omega
    have hd := Finset.gcd_dvd (f := fun i : Fin (n - 1) =>
      ((q ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ : ℤ) -
        (q ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ : ℤ)).natAbs)
      (Finset.mem_univ ⟨n - 2 - j.1, hj'⟩)
    have h1 : (⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : Fin n).rev =
        ⟨n - 2 - j.1, Nat.lt_of_lt_of_le hj' (Nat.sub_le n 1)⟩ := by
      ext; simp [Fin.rev]; omega
    have h2 : (⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : Fin n).rev =
        ⟨n - 2 - j.1 + 1, Nat.add_lt_of_lt_sub hj'⟩ := by
      ext; simp [Fin.rev]; omega
    dsimp only [revVec]
    rw [h1, h2, ← Int.natAbs_neg, neg_sub]
    exact hd

private lemma asymptoticLatticeStep_revVec {n : ℕ} (q : Fin n → ℕ) (N : ℕ) :
    asymptoticLatticeStep (revVec q) N = asymptoticLatticeStep q N := by
  unfold asymptoticLatticeStep latticeBaseGcd
  rw [profileSum_revVec, edgeDiffGcd_revVec]

private lemma scaledDTV_revVec {n : ℕ} (q : Fin n → ℕ) (N : ℕ) (x : Fin n → ℕ) :
    scaledDTV (revVec q) N (revVec x) = scaledDTV q N x := by
  unfold scaledDTV
  rw [profileSum_revVec]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  have h1 : (⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : Fin n).rev =
      ⟨j.rev.1, Nat.lt_of_lt_of_le j.rev.2 (Nat.sub_le n 1)⟩ := by
    ext; simp [Fin.rev]; omega
  have h2 : (⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : Fin n).rev =
      ⟨j.rev.1 + 1, Nat.add_lt_of_lt_sub j.rev.2⟩ := by
    ext; simp [Fin.rev]; omega
  change ((profileSum q : ℤ) *
        ((x (⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : Fin n).rev : ℤ) -
          (x (⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : Fin n).rev : ℤ)) -
        (N : ℤ) *
          ((q (⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : Fin n).rev : ℤ) -
            (q (⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : Fin n).rev : ℤ))).natAbs = _
  rw [h1, h2, ← Int.natAbs_neg]
  have hrev : (Fin.revPerm j).1 = j.rev.1 := rfl
  simp only [hrev]
  congr 1
  ring

private lemma scaledDTVSupport_revVec {n : ℕ} (q : Fin n → ℕ) (N : ℕ) :
    scaledDTVSupport (revVec q) N = scaledDTVSupport q N := by
  ext v
  simp only [scaledDTVSupport, Finset.mem_image, mem_histogramSimplex_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨revVec x, ?_, ?_⟩
    · exact (profileSum_revVec x).trans hx
    · have hrr : revVec (revVec x) = x := funext fun i => by simp [revVec]
      have := scaledDTV_revVec q N (revVec x)
      rw [hrr] at this
      exact this.symm
  · rintro ⟨x, hx, rfl⟩
    exact ⟨revVec x, (profileSum_revVec x).trans hx, scaledDTV_revVec q N x⟩

private lemma actualLatticeStep_revVec {n : ℕ} (q : Fin n → ℕ) (N : ℕ) :
    actualLatticeStep (revVec q) N = actualLatticeStep q N := by
  simp only [actualLatticeStep, scaledDTVSupport_revVec]

/-! ### Complete three-regime formula for `n = 3` and `N >= 3` -/

private def vec3 (x0 x1 x2 : ℕ) : Fin 3 → ℕ :=
  fun i => if i.1 = 0 then x0 else if i.1 = 1 then x1 else x2

private lemma sum_vec3 (x0 x1 x2 : ℕ) : Finset.univ.sum (vec3 x0 x1 x2) = x0 + x1 + x2 := by
  rw [Fin.sum_univ_three]
  rfl

private lemma profileSum_three (q : Fin 3 → ℕ) : profileSum q = q 0 + q 1 + q 2 :=
  Fin.sum_univ_three q

private lemma scaledDTV_three_cast (q : Fin 3 → ℕ) (N : ℕ) (x : Fin 3 → ℕ) :
    (scaledDTV q N x : ℤ) =
      |(profileSum q : ℤ) * ((x 1 : ℤ) - (x 0 : ℤ)) - (N : ℤ) * ((q 1 : ℤ) - (q 0 : ℤ))| +
        |(profileSum q : ℤ) * ((x 2 : ℤ) - (x 1 : ℤ)) - (N : ℤ) * ((q 2 : ℤ) - (q 1 : ℤ))| := by
  rw [scaledDTV_cast_int]
  change Finset.sum (Finset.univ : Finset (Fin 2)) (fun j => |edgeInt q N x j|) = _
  rw [Fin.sum_univ_two]
  rfl

private lemma actualLatticeStep_three_reg3_lt (q : Fin 3 → ℕ) (hq : ∀ i : Fin 3, 0 < q i) {N : ℕ}
    (hord : q 0 ≤ q 2) (hN : 3 ≤ N) (hbc : q 1 < q 2) :
    let a := q 0; let b := q 1; let c := q 2; let L := profileSum q
    let H := actualLatticeStep q N
    (H : ℤ) ∣ (L : ℤ) ∧
      (H : ℤ) ∣ 2 * (N : ℤ) * ((b : ℤ) - (a : ℤ)) ∧
      (H : ℤ) ∣ 2 * (N : ℤ) * ((c : ℤ) - (b : ℤ)) := by
  intro a b c L H
  have hLz : (L : ℤ) = (a : ℤ) + (b : ℤ) + (c : ℤ) := by
    exact_mod_cast profileSum_three q
  have hV : ∀ x0 x1 x2 : ℕ,
      (scaledDTV q N (vec3 x0 x1 x2) : ℤ) =
        |(L : ℤ) * ((x1 : ℤ) - (x0 : ℤ)) - (N : ℤ) * ((b : ℤ) - (a : ℤ))| +
          |(L : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) - (N : ℤ) * ((c : ℤ) - (b : ℤ))| :=
    fun x0 x1 x2 => scaledDTV_three_cast q N (vec3 x0 x1 x2)
  have hdvd : ∀ x0 x1 x2 y0 y1 y2 : ℕ, x0 + x1 + x2 = N → y0 + y1 + y2 = N →
      (H : ℤ) ∣ (scaledDTV q N (vec3 x0 x1 x2) : ℤ) -
        (scaledDTV q N (vec3 y0 y1 y2) : ℤ) := fun x0 x1 x2 y0 y1 y2 hx hy =>
    actualLatticeStep_dvd_sub q N ((sum_vec3 x0 x1 x2).trans hx)
      ((sum_vec3 y0 y1 y2).trans hy)
  have hN0' : (0 : ℤ) ≤ (N : ℤ) := by omega
  have hV0N0 : (scaledDTV q N (vec3 0 N 0) : ℤ) = 3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by
    rw [hV]
    have h1 : 0 ≤ (L : ℤ) * ((N : ℤ) - ((0 : ℕ) : ℤ)) - (N : ℤ) * ((b : ℤ) - (a : ℤ)) := by
      push_cast; have := mul_nonneg hN0' (show (0 : ℤ) ≤ 2 * a + c by omega); rw [hLz]; linarith
    have h2 : (L : ℤ) * (((0 : ℕ) : ℤ) - (N : ℤ)) - (N : ℤ) * ((c : ℤ) - (b : ℤ)) ≤ 0 := by
      push_cast; have := mul_nonneg hN0' (show (0 : ℤ) ≤ a + 2 * c by omega); rw [hLz]; linarith
    rw [abs_of_nonneg h1, abs_of_nonpos h2, hLz]; ring
  have hVN00 : (scaledDTV q N (vec3 N 0 0) : ℤ) =
      (N : ℤ) * (L : ℤ) + (N : ℤ) * ((c : ℤ) - (a : ℤ)) := by
    rw [hV]
    have hN0 : (0 : ℤ) ≤ (N : ℤ) := by omega
    have hs1 : (L : ℤ) * (((0 : ℕ) : ℤ) - (N : ℤ)) - (N : ℤ) * ((b : ℤ) - (a : ℤ)) ≤ 0 := by
      push_cast
      have h1 : (L : ℤ) * (0 - (N : ℤ)) - (N : ℤ) * ((b : ℤ) - (a : ℤ)) =
          -((N : ℤ) * ((L : ℤ) + (b : ℤ) - (a : ℤ))) := by ring
      rw [h1]; exact neg_nonpos.mpr (mul_nonneg hN0 (by rw [hLz]; omega))
    have hs2 : (L : ℤ) * (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) -
        (N : ℤ) * ((c : ℤ) - (b : ℤ)) ≤ 0 := by
      push_cast; linarith [mul_nonneg hN0 (show (0 : ℤ) ≤ (c : ℤ) - (b : ℤ) by omega)]
    rw [abs_of_nonpos hs1, abs_of_nonpos hs2]
    ring
  have hN0 : (0 : ℤ) ≤ (N : ℤ) := by omega
  have hN20 : (0 : ℤ) ≤ (N : ℤ) - 2 := by omega
  have hL0 : (0 : ℤ) ≤ (L : ℤ) := by omega
  have hNcb : (0 : ℤ) ≤ (N : ℤ) * ((c : ℤ) - (b : ℤ)) := mul_nonneg hN0 (by omega)
  have hNLge : (N : ℤ) * ((c : ℤ) - (b : ℤ)) ≤ (N : ℤ) * (L : ℤ) :=
    mul_le_mul_of_nonneg_left (by rw [hLz]; omega) hN0
  by_cases hab : a ≤ b
  · have hNba : (0 : ℤ) ≤ (N : ℤ) * ((b : ℤ) - (a : ℤ)) := mul_nonneg hN0 (by omega)
    have hVN10 : (scaledDTV q N (vec3 (N - 1) 1 0) : ℤ) =
        ((N : ℤ) - 1) * (L : ℤ) + (N : ℤ) * ((c : ℤ) - (a : ℤ)) := by
      rw [hV]
      have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
      have hs1 : (L : ℤ) * (((1 : ℕ) : ℤ) - ((N - 1 : ℕ) : ℤ)) -
          (N : ℤ) * ((b : ℤ) - (a : ℤ)) ≤ 0 := by
        push_cast; rw [hN1]
        have : (L : ℤ) * (1 - ((N : ℤ) - 1)) = -(((N : ℤ) - 2) * (L : ℤ)) := by ring
        rw [this]; linarith [mul_nonneg hN20 hL0]
      have hs2 : (L : ℤ) * (((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) -
          (N : ℤ) * ((c : ℤ) - (b : ℤ)) ≤ 0 := by
        push_cast; linarith
      rw [abs_of_nonpos hs1, abs_of_nonpos hs2, hN1]
      ring
    have hdL : (H : ℤ) ∣ (L : ℤ) := by
      have hd := hdvd N 0 0 (N - 1) 1 0 (by omega) (by omega)
      rw [hVN00, hVN10] at hd
      exact dvd_eq hd (by ring)
    have hV00N : (scaledDTV q N (vec3 0 0 N) : ℤ) =
        (N : ℤ) * (L : ℤ) + (N : ℤ) * (b : ℤ) - (N : ℤ) * (a : ℤ) -
          (N : ℤ) * ((c : ℤ) - (b : ℤ)) := by
      rw [hV]
      have hs1 : (L : ℤ) * (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) -
          (N : ℤ) * ((b : ℤ) - (a : ℤ)) ≤ 0 := by push_cast; linarith
      have hs2 : 0 ≤ (L : ℤ) * ((N : ℤ) - ((0 : ℕ) : ℤ)) -
          (N : ℤ) * ((c : ℤ) - (b : ℤ)) := by
        push_cast; rw [sub_zero, mul_comm]; linarith
      rw [abs_of_nonpos hs1, abs_of_nonneg hs2]
      ring
    refine ⟨hdL, ?_, ?_⟩
    · have hd := hdvd N 0 0 0 N 0 (by omega) (by omega)
      rw [hVN00, hV0N0] at hd
      exact dvd_eq (dvd_add hd (dvd_mul_of_dvd_right hdL (N : ℤ))) (by rw [hLz]; ring)
    · have hd := hdvd N 0 0 0 0 N (by omega) (by omega)
      rw [hVN00, hV00N] at hd
      exact dvd_eq (hd) (by ring)
  · have hba : b < a := Nat.lt_of_not_le hab
    have hdL : (H : ℤ) ∣ (L : ℤ) := by
      by_cases hsm : N * (a - b) ≤ (N - 2) * L
      · have hsmz : (N : ℤ) * ((a : ℤ) - (b : ℤ)) ≤ ((N : ℤ) - 2) * (L : ℤ) := by
          zify [show b ≤ a by omega, show 2 ≤ N by omega] at hsm; exact hsm
        have hVN10 : (scaledDTV q N (vec3 (N - 1) 1 0) : ℤ) =
            ((N : ℤ) - 1) * (L : ℤ) + (N : ℤ) * ((c : ℤ) - (a : ℤ)) := by
          rw [hV]
          have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
          have hs1 : (L : ℤ) * (((1 : ℕ) : ℤ) - ((N - 1 : ℕ) : ℤ)) -
              (N : ℤ) * ((b : ℤ) - (a : ℤ)) ≤ 0 := by
            push_cast; rw [hN1]
            have : (L : ℤ) * (1 - ((N : ℤ) - 1)) = -(((N : ℤ) - 2) * (L : ℤ)) := by ring
            rw [this]; linarith
          have hs2 : (L : ℤ) * (((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) -
              (N : ℤ) * ((c : ℤ) - (b : ℤ)) ≤ 0 := by push_cast; linarith
          rw [abs_of_nonpos hs1, abs_of_nonpos hs2, hN1]
          ring
        have hd := hdvd N 0 0 (N - 1) 1 0 (by omega) (by omega)
        rw [hVN00, hVN10] at hd
        exact dvd_eq (hd) (by ring)
      · have hgt : (N - 2) * L < N * (a - b) := Nat.lt_of_not_le hsm
        have h2ab : 2 * (a - b) < L := by have : 0 < b := hq 1; have : a ≤ c := hord; omega
        have hN3 : N = 3 := by
          by_contra hne
          have h4 : 4 ≤ N := by omega
          have h1 : N * (2 * (a - b)) ≤ N * L := Nat.mul_le_mul_left N (le_of_lt h2ab)
          have h2 : N ≤ 2 * (N - 2) := by omega
          have h3 : N * L ≤ 2 * (N - 2) * L := Nat.mul_le_mul_right L h2
          have h5 : 2 * ((N - 2) * L) < 2 * (N * (a - b)) :=
            Nat.mul_lt_mul_of_pos_left hgt (by omega)
          rw [show N * (2 * (a - b)) = 2 * (N * (a - b)) by ring] at h1
          rw [show 2 * (N - 2) * L = 2 * ((N - 2) * L) by ring] at h3
          omega
        subst hN3
        have hgt3 : (L : ℤ) < 3 * ((a : ℤ) - (b : ℤ)) := by
          zify [show b ≤ a by omega] at hgt; linarith
        have hlt3a : 3 * ((a : ℤ) - (b : ℤ)) < 2 * (L : ℤ) := by omega
        have hgt3c : (L : ℤ) < 3 * ((c : ℤ) - (b : ℤ)) := by
          have hac : (a : ℤ) ≤ (c : ℤ) := Int.ofNat_le.mpr hord; linarith
        have hV210 : (scaledDTV q 3 (vec3 2 1 0) : ℤ) =
            3 * ((a : ℤ) + (c : ℤ) - 2 * (b : ℤ)) := by
          rw [hV, abs_of_nonneg (by push_cast; linarith),
          abs_of_nonpos (by push_cast; linarith)]
          ring
        have hV120 : (scaledDTV q 3 (vec3 1 2 0) : ℤ) =
            3 * (L : ℤ) + 3 * ((a : ℤ) + (c : ℤ) - 2 * (b : ℤ)) := by
          rw [hV, abs_of_nonneg (by push_cast; linarith),
          abs_of_nonpos (by push_cast; linarith)]
          ring
        have hV201 : (scaledDTV q 3 (vec3 2 0 1) : ℤ) =
            (L : ℤ) + 3 * ((c : ℤ) - (a : ℤ)) := by
          rw [hV, abs_of_nonpos (by push_cast; linarith),
          abs_of_nonpos (by push_cast; linarith)]
          ring
        have hd3 := hdvd 1 2 0 2 1 0 (by omega) (by omega)
        have hd2 := hdvd 3 0 0 2 0 1 (by omega) (by omega)
        rw [hV120, hV210] at hd3
        rw [hVN00, hV201] at hd2
        exact dvd_eq (dvd_sub hd3 hd2) (by ring)
    have hV00N : (scaledDTV q N (vec3 0 0 N) : ℤ) =
        (N : ℤ) * (L : ℤ) - (N : ℤ) * ((c : ℤ) - (a : ℤ)) := by
      have hNba : (0 : ℤ) ≤ (N : ℤ) * ((a : ℤ) - (b : ℤ)) := mul_nonneg hN0 (by omega)
      rw [hV, abs_of_nonneg (by push_cast; linarith),
        abs_of_nonneg (by push_cast; rw [sub_zero, mul_comm]; linarith)]
      ring
    refine ⟨hdL, ?_, ?_⟩
    · have hd := hdvd N 0 0 0 N 0 (by omega) (by omega)
      rw [hVN00, hV0N0] at hd
      exact dvd_eq (dvd_add hd (dvd_mul_of_dvd_right hdL (N : ℤ))) (by rw [hLz]; ring)
    · have hd := hdvd 0 N 0 0 0 N (by omega) (by omega)
      rw [hV0N0, hV00N] at hd
      exact dvd_eq (dvd_sub hd (dvd_mul_of_dvd_right hdL (N : ℤ))) (by rw [hLz]; ring)

private lemma actualLatticeStep_three_reg3 (q : Fin 3 → ℕ) (hq : ∀ i : Fin 3, 0 < q i)
    (hord : q 0 ≤ q 2) {N : ℕ} (hN : 3 ≤ N)
    (hA : ¬ (N - 1) * profileSum q + N * q 2 < N * q 1)
    (hB : ¬ ((N - 1) * profileSum q + N * q 0 < N * q 1 ∧
      (N - 2) * profileSum q + N * q 2 < N * q 1)) :
    actualLatticeStep q N = asymptoticLatticeStep q N := by
  set a := q 0
  set b := q 1
  set c := q 2
  set L := profileSum q
  have hLdef : L = a + b + c := profileSum_three q
  have ha : 0 < a := hq 0
  have hb : 0 < b := hq 1
  have hc : 0 < c := hq 2
  have hLz : (L : ℤ) = (a : ℤ) + (b : ℤ) + (c : ℤ) := by exact_mod_cast hLdef
  have hV : ∀ x0 x1 x2 : ℕ,
      (scaledDTV q N (vec3 x0 x1 x2) : ℤ) =
        |(L : ℤ) * ((x1 : ℤ) - (x0 : ℤ)) - (N : ℤ) * ((b : ℤ) - (a : ℤ))| +
          |(L : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) - (N : ℤ) * ((c : ℤ) - (b : ℤ))| :=
    fun x0 x1 x2 => scaledDTV_three_cast q N (vec3 x0 x1 x2)
  have hdvd : ∀ x0 x1 x2 y0 y1 y2 : ℕ, x0 + x1 + x2 = N → y0 + y1 + y2 = N →
      (actualLatticeStep q N : ℤ) ∣
        ((scaledDTV q N (vec3 x0 x1 x2) : ℤ) - (scaledDTV q N (vec3 y0 y1 y2) : ℤ)) :=
    fun x0 x1 x2 y0 y1 y2 hx hy =>
      actualLatticeStep_dvd_sub q N ((sum_vec3 x0 x1 x2).trans hx) ((sum_vec3 y0 y1 y2).trans hy)
  have hV0N0 : (scaledDTV q N (vec3 0 N 0) : ℤ) = 3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by
    rw [hV]
    have h1 : 0 ≤ (L : ℤ) * ((N : ℤ) - ((0 : ℕ) : ℤ)) - (N : ℤ) * ((b : ℤ) - (a : ℤ)) := by
      push_cast; rw [hLz]; nlinarith
    have h2 : (L : ℤ) * (((0 : ℕ) : ℤ) - (N : ℤ)) - (N : ℤ) * ((c : ℤ) - (b : ℤ)) ≤ 0 := by
      push_cast; rw [hLz]; nlinarith
    rw [abs_of_nonneg h1, abs_of_nonpos h2, hLz]; push_cast; ring
  have hbranch : ∀ x0 x1 x2 : ℕ, x0 + x1 + x2 = N →
      (L : ℤ) * ((x1 : ℤ) - (x0 : ℤ)) - (N : ℤ) * ((b : ℤ) - (a : ℤ)) ≤ 0 →
      0 ≤ (L : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) - (N : ℤ) * ((c : ℤ) - (b : ℤ)) →
      (scaledDTV q N (vec3 x0 x1 x2) : ℤ) =
        3 * (L : ℤ) * ((N : ℤ) - (x1 : ℤ)) - 3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by
    intro x0 x1 x2 hx hy1 hy2
    rw [hV, abs_of_nonpos hy1, abs_of_nonneg hy2, hLz]
    have hxz : (x2 : ℤ) = (N : ℤ) - (x0 : ℤ) - (x1 : ℤ) := by omega
    rw [hxz]; ring
  set H := actualLatticeStep q N
  have hAle : N * b ≤ (N - 1) * L + N * c := Nat.le_of_not_lt hA
  suffices hpair : (H : ℤ) ∣ (L : ℤ) ∧
      (H : ℤ) ∣ 2 * (N : ℤ) * ((b : ℤ) - (a : ℤ)) ∧
      (H : ℤ) ∣ 2 * (N : ℤ) * ((c : ℤ) - (b : ℤ)) by
    refine eq_asymptoticLatticeStep_of_dvd (by omega) hq hpair.1 ?_
    intro j
    fin_cases j
    · exact hpair.2.1
    · exact hpair.2.2
  have hLz : (L : ℤ) = (a : ℤ) + (b : ℤ) + (c : ℤ) := by exact_mod_cast hLdef
  by_cases hbc2 : (N - 2) * L + N * c < N * b
  · have hBale : N * b ≤ (N - 1) * L + N * a := by
      by_contra hlt
      exact hB ⟨Nat.lt_of_not_le hlt, hbc2⟩
    have hbc2z : ((N : ℤ) - 2) * (L : ℤ) + (N : ℤ) * (c : ℤ) < (N : ℤ) * (b : ℤ) := by
      zify [show 2 ≤ N by omega] at hbc2; exact hbc2
    have hBalez : (N : ℤ) * (b : ℤ) ≤ ((N : ℤ) - 1) * (L : ℤ) + (N : ℤ) * (a : ℤ) := by
      zify [show 1 ≤ N by omega] at hBale; exact hBale
    have hAlez : (N : ℤ) * (b : ℤ) ≤ ((N : ℤ) - 1) * (L : ℤ) + (N : ℤ) * (c : ℤ) := by
      zify [show 1 ≤ N by omega] at hAle; exact hAle
    have hVN00 : (scaledDTV q N (vec3 N 0 0) : ℤ) =
        3 * (N : ℤ) * (L : ℤ) - 3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by
      have := hbranch N 0 0 (by omega) (by push_cast; nlinarith) (by push_cast; nlinarith)
      push_cast at this; linarith
    have hVN10 : (scaledDTV q N (vec3 (N - 1) 1 0) : ℤ) =
        3 * ((N : ℤ) - 1) * (L : ℤ) - 3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by
      have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
      have := hbranch (N - 1) 1 0 (by omega)
        (by push_cast; rw [hN1]; nlinarith) (by push_cast; nlinarith)
      push_cast at this; linarith
    have hd3L : (H : ℤ) ∣ 3 * (L : ℤ) := by
      have hd := hdvd N 0 0 (N - 1) 1 0 (by omega) (by omega)
      rw [hVN00, hVN10] at hd
      exact dvd_eq (hd) (by ring)
    have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
    have hN1L : (L : ℤ) * ((N : ℤ) - 1) = ((N : ℤ) - 1) * (L : ℤ) := mul_comm _ _
    have hN2L : (L : ℤ) * (1 - ((N : ℤ) - 1)) = -(((N : ℤ) - 2) * (L : ℤ)) := by ring
    have hVp : (scaledDTV q N (vec3 0 (N - 1) 1) : ℤ) =
        (L : ℤ) - (N : ℤ) * ((c : ℤ) - (a : ℤ)) := by
      rw [hV]
      have hs1 : 0 ≤ (L : ℤ) * (((N - 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) -
          (N : ℤ) * ((b : ℤ) - (a : ℤ)) := by
        push_cast; rw [hN1, sub_zero, hN1L]; linarith
      have hs2 : 0 ≤ (L : ℤ) * (((1 : ℕ) : ℤ) - ((N - 1 : ℕ) : ℤ)) -
          (N : ℤ) * ((c : ℤ) - (b : ℤ)) := by
        push_cast; rw [hN1, hN2L]; linarith
      rw [abs_of_nonneg hs1, abs_of_nonneg hs2, hN1]
      ring
    have hVm : (scaledDTV q N (vec3 1 (N - 1) 0) : ℤ) =
        (L : ℤ) + (N : ℤ) * ((c : ℤ) - (a : ℤ)) := by
      rw [hV]
      have hs1 : (L : ℤ) * (((N - 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) -
          (N : ℤ) * ((b : ℤ) - (a : ℤ)) ≤ 0 := by
        push_cast; rw [hN1]
        have hNac : (N : ℤ) * (a : ℤ) ≤ (N : ℤ) * (c : ℤ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hord) (by omega)
        have : (L : ℤ) * ((N : ℤ) - 1 - 1) = ((N : ℤ) - 2) * (L : ℤ) := by ring
        rw [this]; linarith
      have hs2 : (L : ℤ) * (((0 : ℕ) : ℤ) - ((N - 1 : ℕ) : ℤ)) -
          (N : ℤ) * ((c : ℤ) - (b : ℤ)) ≤ 0 := by
        push_cast; rw [hN1]
        have : (L : ℤ) * (0 - ((N : ℤ) - 1)) = -(((N : ℤ) - 1) * (L : ℤ)) := by ring
        rw [this]; linarith
      rw [abs_of_nonpos hs1, abs_of_nonpos hs2, hN1]
      ring
    have hdL : (H : ℤ) ∣ (L : ℤ) := by
      have hd1 := hdvd 0 (N - 1) 1 0 N 0 (by omega) (by omega)
      have hd2 := hdvd 1 (N - 1) 0 N 0 0 (by omega) (by omega)
      rw [hVp, hV0N0] at hd1
      rw [hVm, hVN00] at hd2
      have hd2L : (H : ℤ) ∣ 2 * (L : ℤ) := by
        exact dvd_eq (dvd_add (dvd_add hd1 hd2) (dvd_mul_of_dvd_left hd3L (N : ℤ))) (by ring)
      exact dvd_eq (dvd_sub hd3L hd2L) (by ring)
    refine ⟨hdL, ?_, ?_⟩
    · have hd := hdvd 1 (N - 1) 0 0 N 0 (by omega) (by omega)
      rw [hVm, hV0N0] at hd
      have : 2 * (N : ℤ) * ((b : ℤ) - (a : ℤ)) =
          ((L : ℤ) + (N : ℤ) * ((c : ℤ) - (a : ℤ)) - 3 * (N : ℤ) * ((a : ℤ) + (c : ℤ))) +
            (2 * (N : ℤ) - 1) * (L : ℤ) := by
        rw [hLz]; ring
      rw [this]
      exact dvd_add hd (dvd_mul_of_dvd_right hdL _)
    · have hd := hdvd 1 (N - 1) 0 N 0 0 (by omega) (by omega)
      rw [hVm, hVN00] at hd
      have : 2 * (N : ℤ) * ((c : ℤ) - (b : ℤ)) =
          ((L : ℤ) + (N : ℤ) * ((c : ℤ) - (a : ℤ)) -
              (3 * (N : ℤ) * (L : ℤ) - 3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)))) +
            ((N : ℤ) - 1) * (L : ℤ) := by
        rw [hLz]; ring
      rw [this]
      exact dvd_add hd (dvd_mul_of_dvd_right hdL _)
  · by_cases hcb : c ≤ b
    · have hbc2le : N * (b - c) ≤ (N - 2) * L := by
        have := Nat.le_of_not_lt hbc2
        have : N * (b - c) = N * b - N * c := Nat.mul_sub_left_distrib N b c
        omega
      set u := N * (b - c)
      set v := N * (b - a)
      have huv : u ≤ v := Nat.mul_le_mul_left N (by omega)
      have hule : u ≤ (N - 2) * L := hbc2le
      have hLpos : 0 < L := by omega
      set khi := (N * L - u) / L
      have hkhi_ge : 2 ≤ khi := by
        refine (Nat.le_div_iff_mul_le hLpos).mpr ?_
        have hNL : 2 * L + (N - 2) * L = N * L := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hkhi_le : khi ≤ N :=
        Nat.div_le_of_le_mul (by rw [mul_comm]; exact Nat.sub_le _ _)
      have hkhi_mul : khi * L ≤ N * L - u := Nat.div_mul_le_self _ L
      have hkhi_gt : N * L - u < (khi + 1) * L := by
        have h := Nat.lt_div_mul_add (a := N * L - u) hLpos
        rwa [show khi * L + L = (khi + 1) * L by ring] at h
      have hkhi_low : N * L ≤ 2 * khi * L + v := by
        by_cases hk3 : 3 ≤ khi
        · have : N * L - u ≤ 2 * khi * L := by
            have : khi + 1 ≤ 2 * khi := by omega
            exact le_trans (le_of_lt hkhi_gt) (Nat.mul_le_mul_right L this)
          omega
        · have hk2 : khi = 2 := by omega
          rw [hk2] at hkhi_gt ⊢
          have : 3 * L + (N - 3) * L = N * L := by rw [← Nat.add_mul]; congr 1; omega
          omega
      have hVk : ∀ k : ℕ, k ≤ N → k * L + u ≤ N * L → N * L ≤ 2 * k * L + v →
          (scaledDTV q N (vec3 k (N - k) 0) : ℤ) =
            (k : ℤ) * (L : ℤ) + (N : ℤ) * ((c : ℤ) - (a : ℤ)) := by
        intro k hk hku hkv
        rw [hV]
        have hNk : ((N - k : ℕ) : ℤ) = (N : ℤ) - (k : ℤ) := by omega
        have huz : (u : ℤ) = (N : ℤ) * ((b : ℤ) - (c : ℤ)) := by
          dsimp [u]; zify [hcb]
        have hvz : (v : ℤ) = (N : ℤ) * ((b : ℤ) - (a : ℤ)) := by
          dsimp [v]; zify [show a ≤ b by omega]
        have hkuz : (k : ℤ) * (L : ℤ) + (u : ℤ) ≤ (N : ℤ) * (L : ℤ) := by exact_mod_cast hku
        have hkvz : (N : ℤ) * (L : ℤ) ≤ 2 * (k : ℤ) * (L : ℤ) + (v : ℤ) := by
          exact_mod_cast hkv
        have hs1 : (L : ℤ) * (((N - k : ℕ) : ℤ) - (k : ℤ)) -
            (N : ℤ) * ((b : ℤ) - (a : ℤ)) ≤ 0 := by
          rw [hNk]
          have : (L : ℤ) * ((N : ℤ) - (k : ℤ) - (k : ℤ)) =
              (N : ℤ) * (L : ℤ) - 2 * (k : ℤ) * (L : ℤ) := by ring
          rw [this]; linarith
        have hs2 : (L : ℤ) * (((0 : ℕ) : ℤ) - ((N - k : ℕ) : ℤ)) -
            (N : ℤ) * ((c : ℤ) - (b : ℤ)) ≤ 0 := by
          push_cast; rw [hNk]
          have : (L : ℤ) * (0 - ((N : ℤ) - (k : ℤ))) =
              (k : ℤ) * (L : ℤ) - (N : ℤ) * (L : ℤ) := by ring
          rw [this]; linarith
        rw [abs_of_nonpos hs1, abs_of_nonpos hs2, hNk]
        ring
      have hVN00 : (scaledDTV q N (vec3 N 0 0) : ℤ) =
          3 * (N : ℤ) * (L : ℤ) - 3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by
        have hcbz : (c : ℤ) ≤ (b : ℤ) := Int.ofNat_le.mpr hcb
        have h := hbranch N 0 0 (by omega)
          (by
            have h1 : (L : ℤ) * (0 - (N : ℤ)) = -((N : ℤ) * (L : ℤ)) := by ring
            have h2 : -(N : ℤ) * (L : ℤ) ≤ (N : ℤ) * ((b : ℤ) - (a : ℤ)) := by
              have : -(L : ℤ) ≤ (b : ℤ) - (a : ℤ) := by rw [hLz]; omega
              have hm := mul_le_mul_of_nonneg_left this (show (0 : ℤ) ≤ (N : ℤ) by omega)
              linarith
            push_cast; linarith)
          (by
            have hm : (0 : ℤ) ≤ (N : ℤ) * ((b : ℤ) - (c : ℤ)) :=
              mul_nonneg (by omega) (by linarith)
            push_cast; linarith)
        push_cast at h; linarith
      have huNL : u ≤ N * L := le_trans hule (Nat.mul_le_mul_right L (by omega))
      have hdL : (H : ℤ) ∣ (L : ℤ) := by
        by_cases hprev : N * L ≤ 2 * (khi - 1) * L + v
        · have hk1 : khi - 1 ≤ N := by omega
          have hk1u : (khi - 1) * L + u ≤ N * L := by
            have : (khi - 1) * L ≤ khi * L := Nat.mul_le_mul_right L (Nat.sub_le _ _)
            omega
          have hd := hdvd khi (N - khi) 0 (khi - 1) (N - (khi - 1)) 0 (by omega) (by omega)
          rw [hVk khi hkhi_le (by omega) hkhi_low, hVk (khi - 1) hk1 hk1u hprev] at hd
          have hk1z : ((khi - 1 : ℕ) : ℤ) = (khi : ℤ) - 1 := by omega
          rw [hk1z] at hd
          exact dvd_eq hd (by ring)
        · have hprevlt : 2 * (khi - 1) * L + v < N * L := Nat.lt_of_not_le hprev
          have hk2 : khi = 2 := by
            by_contra hne
            have hk3 : 3 ≤ khi := by omega
            have : khi + 1 ≤ 2 * (khi - 1) := by omega
            have h1 : (khi + 1) * L ≤ 2 * (khi - 1) * L := Nat.mul_le_mul_right L this
            omega
          have hvlt : v < (N - 2) * L := by
            rw [hk2] at hprevlt
            have : 2 * L + (N - 2) * L = N * L := by
              rw [← Nat.add_mul]; congr 1; omega
            omega
          have hugt : (N - 3) * L < u := by
            rw [hk2] at hkhi_gt
            have : 3 * L + (N - 3) * L = N * L := by
              rw [← Nat.add_mul]; congr 1; omega
            omega
          have huz : (u : ℤ) = (N : ℤ) * ((b : ℤ) - (c : ℤ)) := by
            dsimp [u]; zify [hcb]
          have hvz : (v : ℤ) = (N : ℤ) * ((b : ℤ) - (a : ℤ)) := by
            dsimp [v]; zify [show a ≤ b by omega]
          have hvltz : (v : ℤ) < ((N : ℤ) - 2) * (L : ℤ) := by
            zify [show 2 ≤ N by omega] at hvlt; exact hvlt
          have hugtz : ((N : ℤ) - 3) * (L : ℤ) < (u : ℤ) := by
            zify [hN] at hugt; exact hugt
          have hV1N10 : (scaledDTV q N (vec3 1 (N - 1) 0) : ℤ) =
              3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) - 3 * (L : ℤ) := by
            rw [hV]
            have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
            have hs1 : 0 ≤ (L : ℤ) * (((N - 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) -
                (N : ℤ) * ((b : ℤ) - (a : ℤ)) := by
              push_cast; rw [hN1]
              have : (L : ℤ) * ((N : ℤ) - 1 - 1) = ((N : ℤ) - 2) * (L : ℤ) := by ring
              rw [this]; linarith
            have hs2 : (L : ℤ) * (((0 : ℕ) : ℤ) - ((N - 1 : ℕ) : ℤ)) -
                (N : ℤ) * ((c : ℤ) - (b : ℤ)) ≤ 0 := by
              push_cast; rw [hN1]
              have : (L : ℤ) * (0 - ((N : ℤ) - 1)) = -(((N : ℤ) - 1) * (L : ℤ)) := by ring
              have hL0 : 0 < (L : ℤ) := Int.ofNat_lt.mpr hLpos
              have hub : (u : ℤ) ≤ ((N : ℤ) - 2) * (L : ℤ) := by
                zify [show 2 ≤ N by omega] at hule; exact hule
              rw [this]; linarith
            rw [abs_of_nonneg hs1, abs_of_nonpos hs2, hN1, hLz]
            ring
          have hd3L : (H : ℤ) ∣ 3 * (L : ℤ) := by
            have hd := hdvd 0 N 0 1 (N - 1) 0 (by omega) (by omega)
            rw [hV0N0, hV1N10] at hd
            exact dvd_eq (hd) (by ring)
          have hV20 : (scaledDTV q N (vec3 2 (N - 2) 0) : ℤ) =
              2 * (L : ℤ) + (N : ℤ) * ((c : ℤ) - (a : ℤ)) := by
            have := hVk 2 (by omega) (by rw [hk2] at hkhi_mul; omega)
              (by rw [hk2] at hkhi_low; exact hkhi_low)
            simpa using this
          have hV02 : (scaledDTV q N (vec3 0 (N - 2) 2) : ℤ) =
              2 * (L : ℤ) - (N : ℤ) * ((c : ℤ) - (a : ℤ)) := by
            rw [hV]
            have hN2 : ((N - 2 : ℕ) : ℤ) = (N : ℤ) - 2 := by omega
            have hs1 : 0 ≤ (L : ℤ) * (((N - 2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) -
                (N : ℤ) * ((b : ℤ) - (a : ℤ)) := by
              push_cast; rw [hN2]
              have : (L : ℤ) * ((N : ℤ) - 2 - 0) = ((N : ℤ) - 2) * (L : ℤ) := by ring
              rw [this]; linarith
            have hs2 : 0 ≤ (L : ℤ) * (((2 : ℕ) : ℤ) - ((N - 2 : ℕ) : ℤ)) -
                (N : ℤ) * ((c : ℤ) - (b : ℤ)) := by
              push_cast; rw [hN2]
              have : (L : ℤ) * (2 - ((N : ℤ) - 2)) = -(((N : ℤ) - 4) * (L : ℤ)) := by ring
              have hL0 : 0 < (L : ℤ) := Int.ofNat_lt.mpr hLpos
              rw [this]; linarith
            rw [abs_of_nonneg hs1, abs_of_nonneg hs2, hN2]
            ring
          have hd1 := hdvd 2 (N - 2) 0 0 N 0 (by omega) (by omega)
          have hd2 := hdvd 0 (N - 2) 2 N 0 0 (by omega) (by omega)
          rw [hV20, hV0N0] at hd1
          rw [hV02, hVN00] at hd2
          exact dvd_eq
            (dvd_add (dvd_add hd1 hd2) (dvd_mul_of_dvd_left hd3L ((N : ℤ) - 1))) (by ring)
      have hVkhi := hVk khi hkhi_le (by omega) hkhi_low
      refine ⟨hdL, ?_, ?_⟩
      · have hd := hdvd khi (N - khi) 0 0 N 0 (by omega) (by omega)
        rw [hVkhi, hV0N0] at hd
        have : 2 * (N : ℤ) * ((b : ℤ) - (a : ℤ)) =
            ((khi : ℤ) * (L : ℤ) + (N : ℤ) * ((c : ℤ) - (a : ℤ)) -
                3 * (N : ℤ) * ((a : ℤ) + (c : ℤ))) +
              (2 * (N : ℤ) - (khi : ℤ)) * (L : ℤ) := by
          rw [hLz]; ring
        rw [this]
        exact dvd_add hd (dvd_mul_of_dvd_right hdL _)
      · have hd := hdvd khi (N - khi) 0 N 0 0 (by omega) (by omega)
        rw [hVkhi, hVN00] at hd
        have : 2 * (N : ℤ) * ((c : ℤ) - (b : ℤ)) =
            ((khi : ℤ) * (L : ℤ) + (N : ℤ) * ((c : ℤ) - (a : ℤ)) -
                (3 * (N : ℤ) * (L : ℤ) - 3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)))) +
              ((N : ℤ) - (khi : ℤ)) * (L : ℤ) := by
          rw [hLz]; ring
        rw [this]
        exact dvd_add hd (dvd_mul_of_dvd_right hdL _)
    · exact actualLatticeStep_three_reg3_lt q hq hord hN (Nat.lt_of_not_le hcb)
private lemma actualLatticeStep_three_ord (q : Fin 3 → ℕ) (hq : ∀ i : Fin 3, 0 < q i)
    (hord : q 0 ≤ q 2) {N : ℕ} (hN : 3 ≤ N) :
    actualLatticeStep q N = closedFormStepThree q N := by
  set a := q 0
  set b := q 1
  set c := q 2
  set L := profileSum q
  have hLdef : L = a + b + c := profileSum_three q
  have ha : 0 < a := hq 0
  have hb : 0 < b := hq 1
  have hc : 0 < c := hq 2
  have hmin : min (q 0) (q 2) = a := Nat.min_eq_left hord
  have hmax : max (q 0) (q 2) = c := Nat.max_eq_right hord
  have hV : ∀ x0 x1 x2 : ℕ,
      (scaledDTV q N (vec3 x0 x1 x2) : ℤ) =
        |(L : ℤ) * ((x1 : ℤ) - (x0 : ℤ)) - (N : ℤ) * ((b : ℤ) - (a : ℤ))| +
          |(L : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) - (N : ℤ) * ((c : ℤ) - (b : ℤ))| := by
    intro x0 x1 x2
    rw [scaledDTV_three_cast]
    rfl
  have hdvd : ∀ x0 x1 x2 y0 y1 y2 : ℕ, x0 + x1 + x2 = N → y0 + y1 + y2 = N →
      (actualLatticeStep q N : ℤ) ∣
        ((scaledDTV q N (vec3 x0 x1 x2) : ℤ) - (scaledDTV q N (vec3 y0 y1 y2) : ℤ)) := by
    intro x0 x1 x2 y0 y1 y2 hx hy
    exact actualLatticeStep_dvd_sub q N ((sum_vec3 x0 x1 x2).trans hx)
      ((sum_vec3 y0 y1 y2).trans hy)
  have hLz : (L : ℤ) = (a : ℤ) + (b : ℤ) + (c : ℤ) := by exact_mod_cast hLdef
  have hV0N0 : (scaledDTV q N (vec3 0 N 0) : ℤ) = 3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by
    rw [hV]
    have h1 : 0 ≤ (L : ℤ) * ((N : ℤ) - ((0 : ℕ) : ℤ)) - (N : ℤ) * ((b : ℤ) - (a : ℤ)) := by
      push_cast; rw [hLz]; nlinarith
    have h2 : (L : ℤ) * (((0 : ℕ) : ℤ) - (N : ℤ)) - (N : ℤ) * ((c : ℤ) - (b : ℤ)) ≤ 0 := by
      push_cast; rw [hLz]; nlinarith
    rw [abs_of_nonneg h1, abs_of_nonpos h2, hLz]; push_cast; ring
  have hbranch : ∀ x : Fin 3 → ℕ, Finset.univ.sum x = N →
      (L : ℤ) * ((x 1 : ℤ) - (x 0 : ℤ)) - (N : ℤ) * ((b : ℤ) - (a : ℤ)) ≤ 0 →
      0 ≤ (L : ℤ) * ((x 2 : ℤ) - (x 1 : ℤ)) - (N : ℤ) * ((c : ℤ) - (b : ℤ)) →
      (scaledDTV q N x : ℤ) =
        3 * (L : ℤ) * ((N : ℤ) - (x 1 : ℤ)) - 3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by
    intro x hx hy1 hy2
    rw [scaledDTV_three_cast, abs_of_nonpos hy1, abs_of_nonneg hy2]
    have hxz : (x 0 : ℤ) + (x 1 : ℤ) + (x 2 : ℤ) = (N : ℤ) := by
      rw [Fin.sum_univ_three] at hx
      exact_mod_cast hx
    have hLz : (L : ℤ) = (a : ℤ) + (b : ℤ) + (c : ℤ) := by exact_mod_cast hLdef
    change -((L : ℤ) * ((x 1 : ℤ) - (x 0 : ℤ)) - (N : ℤ) * ((b : ℤ) - (a : ℤ))) +
        ((L : ℤ) * ((x 2 : ℤ) - (x 1 : ℤ)) - (N : ℤ) * ((c : ℤ) - (b : ℤ))) = _
    have : (x 2 : ℤ) = (N : ℤ) - (x 0 : ℤ) - (x 1 : ℤ) := by linarith
    rw [this, hLz]; ring
  dsimp only [closedFormStepThree]
  rw [hmin, hmax]
  change actualLatticeStep q N =
    if (N - 1) * L + N * c < N * b then
      3 * Nat.gcd L (2 * N * (a + c))
    else if (N - 1) * L + N * a < N * b ∧ (N - 2) * L + N * c < N * b then
      Nat.gcd (3 * L) (Nat.gcd (6 * N * (a + c)) (2 * ((N - 1) * L + N * c - N * b)))
    else
      asymptoticLatticeStep q N
  split_ifs with hA hB
  · set h := 3 * Nat.gcd L (2 * N * (a + c))
    have h3L : (h : ℤ) ∣ 3 * (L : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.mul_dvd_mul_left 3 (Nat.gcd_dvd_left _ _))
    have h6N : (h : ℤ) ∣ 6 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by
      have : h ∣ 3 * (2 * N * (a + c)) := Nat.mul_dvd_mul_left 3 (Nat.gcd_dvd_right _ _)
      have hz := Int.natCast_dvd_natCast.mpr this
      push_cast at hz
      exact dvd_eq (hz) (by ring)
    refine Nat.dvd_antisymm ?_ ?_
    · have hAz : ((N : ℤ) - 1) * (L : ℤ) + (N : ℤ) * (c : ℤ) < (N : ℤ) * (b : ℤ) := by
        zify [show 1 ≤ N by omega] at hA; exact_mod_cast hA
      have hacz : (a : ℤ) ≤ (c : ℤ) := by exact_mod_cast hord
      have hLposz : 0 < (L : ℤ) := by omega
      have hNz : (3 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
      have hN1z : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
      have hN2z : ((N - 2 : ℕ) : ℤ) = (N : ℤ) - 2 := by omega
      have hV1 : (scaledDTV q N (vec3 0 (N - 1) 1) : ℤ) =
          3 * (L : ℤ) - 3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by
        have hb1 := hbranch (vec3 0 (N - 1) 1) (by rw [sum_vec3]; omega)
          (by change (L : ℤ) * (((N - 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) - _ ≤ 0
              push_cast; rw [hN1z]; nlinarith)
          (by change 0 ≤ (L : ℤ) * (((1 : ℕ) : ℤ) - ((N - 1 : ℕ) : ℤ)) - _
              push_cast; rw [hN1z]; linarith)
        change _ = 3 * (L : ℤ) * ((N : ℤ) - ((N - 1 : ℕ) : ℤ)) - _ at hb1
        rw [hN1z] at hb1; linarith
      have hV2 : (scaledDTV q N (vec3 0 (N - 2) 2) : ℤ) =
          6 * (L : ℤ) - 3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by
        have hb2 := hbranch (vec3 0 (N - 2) 2) (by rw [sum_vec3]; omega)
          (by change (L : ℤ) * (((N - 2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) - _ ≤ 0
              push_cast; rw [hN2z]; nlinarith)
          (by change 0 ≤ (L : ℤ) * (((2 : ℕ) : ℤ) - ((N - 2 : ℕ) : ℤ)) - _
              push_cast; rw [hN2z]; linarith)
        change _ = 3 * (L : ℤ) * ((N : ℤ) - ((N - 2 : ℕ) : ℤ)) - _ at hb2
        rw [hN2z] at hb2; linarith
      have hd3L : (actualLatticeStep q N : ℤ) ∣ 3 * (L : ℤ) := by
        have hd12 := hdvd 0 (N - 2) 2 0 (N - 1) 1 (by omega) (by omega)
        rw [hV2, hV1] at hd12
        exact dvd_eq (hd12) (by ring)
      have hd6N : (actualLatticeStep q N : ℤ) ∣ 6 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by
        have hd10 := hdvd 0 (N - 1) 1 0 N 0 (by omega) (by omega)
        rw [hV1, hV0N0] at hd10
        have := dvd_sub hd3L hd10
        exact dvd_eq (this) (by ring)
      have h1 : actualLatticeStep q N ∣ 3 * L := Int.natCast_dvd_natCast.mp (by exact_mod_cast hd3L)
      have h2 : actualLatticeStep q N ∣ 3 * (2 * N * (a + c)) := by
        refine Int.natCast_dvd_natCast.mp ?_
        push_cast
        exact dvd_eq (hd6N) (by ring)
      simpa only [h, Nat.gcd_mul_left] using Nat.dvd_gcd h1 h2
    · refine dvd_actualLatticeStep_of_modEq q N h (3 * (N : ℤ) * ((a : ℤ) + (c : ℤ))) ?_
      intro x hx
      by_cases hxN : x 1 = N
      · have hsum3 : x 0 + x 1 + x 2 = N := (Fin.sum_univ_three x).symm.trans hx
        have hx0 : x 0 = 0 := by omega
        have hx2 : x 2 = 0 := by omega
        have hxeq : x = vec3 0 N 0 := by
          ext i
          fin_cases i <;> simp [vec3, hx0, hxN, hx2]
        rw [hxeq, hV0N0, sub_self]
        exact dvd_zero _
      · have hAz : ((N : ℤ) - 1) * (L : ℤ) + (N : ℤ) * (c : ℤ) < (N : ℤ) * (b : ℤ) := by
          zify [show 1 ≤ N by omega] at hA; exact_mod_cast hA
        have hacz : (a : ℤ) ≤ (c : ℤ) := by exact_mod_cast hord
        have hsum3 : x 0 + x 1 + x 2 = N := (Fin.sum_univ_three x).symm.trans hx
        have hx1z : (x 1 : ℤ) ≤ (N : ℤ) - 1 := by omega
        have hLposz : 0 < (L : ℤ) := by omega
        have hNz : (1 : ℤ) ≤ (N : ℤ) := by omega
        have hb' := hbranch x hx (by nlinarith) (by nlinarith)
        rw [hb']
        have heq : 3 * (L : ℤ) * ((N : ℤ) - (x 1 : ℤ)) - 3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) -
            3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) =
            (3 * (L : ℤ)) * ((N : ℤ) - (x 1 : ℤ)) - 6 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by ring
        rw [heq]
        exact dvd_sub (dvd_mul_of_dvd_left h3L _) h6N
  · rcases hB with ⟨hBa, hBc⟩
    have hAle : N * b ≤ (N - 1) * L + N * c := Nat.le_of_not_lt hA
    set w := (N - 1) * L + N * c - N * b
    set h := Nat.gcd (3 * L) (Nat.gcd (6 * N * (a + c)) (2 * w))
    have hBaz : ((N : ℤ) - 1) * (L : ℤ) + (N : ℤ) * (a : ℤ) < (N : ℤ) * (b : ℤ) := by
      zify [show 1 ≤ N by omega] at hBa; exact_mod_cast hBa
    have hBcz : ((N : ℤ) - 2) * (L : ℤ) + (N : ℤ) * (c : ℤ) < (N : ℤ) * (b : ℤ) := by
      zify [show 2 ≤ N by omega] at hBc; exact_mod_cast hBc
    have hAlez : (N : ℤ) * (b : ℤ) ≤ ((N : ℤ) - 1) * (L : ℤ) + (N : ℤ) * (c : ℤ) := by
      zify [show 1 ≤ N by omega] at hAle; exact_mod_cast hAle
    have hN1z : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
    have hN2z : ((N - 2 : ℕ) : ℤ) = (N : ℤ) - 2 := by omega
    have hLposz : 0 < (L : ℤ) := by omega
    have hwz : (w : ℤ) = ((N : ℤ) - 1) * (L : ℤ) + (N : ℤ) * (c : ℤ) - (N : ℤ) * (b : ℤ) := by
      dsimp [w]; zify [hAle, show 1 ≤ N by omega]
    have hV1 : (scaledDTV q N (vec3 0 (N - 1) 1) : ℤ) =
        3 * (L : ℤ) - 3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by
      have hb1 := hbranch (vec3 0 (N - 1) 1) (by rw [sum_vec3]; omega)
        (by change (L : ℤ) * (((N - 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) - _ ≤ 0
            push_cast; rw [hN1z]; linarith)
        (by change 0 ≤ (L : ℤ) * (((1 : ℕ) : ℤ) - ((N - 1 : ℕ) : ℤ)) - _
            push_cast; rw [hN1z]; linarith)
      change _ = 3 * (L : ℤ) * ((N : ℤ) - ((N - 1 : ℕ) : ℤ)) - _ at hb1
      rw [hN1z] at hb1; linarith
    have hV2 : (scaledDTV q N (vec3 0 (N - 2) 2) : ℤ) =
        6 * (L : ℤ) - 3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by
      have hb2 := hbranch (vec3 0 (N - 2) 2) (by rw [sum_vec3]; omega)
        (by change (L : ℤ) * (((N - 2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) - _ ≤ 0
            push_cast; rw [hN2z]; linarith)
        (by change 0 ≤ (L : ℤ) * (((2 : ℕ) : ℤ) - ((N - 2 : ℕ) : ℤ)) - _
            push_cast; rw [hN2z]; linarith)
      change _ = 3 * (L : ℤ) * ((N : ℤ) - ((N - 2 : ℕ) : ℤ)) - _ at hb2
      rw [hN2z] at hb2; linarith
    have hVsp : (scaledDTV q N (vec3 1 (N - 1) 0) : ℤ) =
        (scaledDTV q N (vec3 0 (N - 1) 1) : ℤ) + 2 * (w : ℤ) := by
      rw [hV 1 (N - 1) 0, hV1, hwz]
      have hy1 : (L : ℤ) * (((N - 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) -
          (N : ℤ) * ((b : ℤ) - (a : ℤ)) ≤ 0 := by push_cast; rw [hN1z]; linarith
      have hy2 : (L : ℤ) * (((0 : ℕ) : ℤ) - ((N - 1 : ℕ) : ℤ)) -
          (N : ℤ) * ((c : ℤ) - (b : ℤ)) ≤ 0 := by push_cast; rw [hN1z]; linarith
      rw [abs_of_nonpos hy1, abs_of_nonpos hy2, hN1z, hLz]; push_cast; ring
    refine Nat.dvd_antisymm ?_ ?_
    · have hd3L : (actualLatticeStep q N : ℤ) ∣ 3 * (L : ℤ) := by
        have hd12 := hdvd 0 (N - 2) 2 0 (N - 1) 1 (by omega) (by omega)
        rw [hV2, hV1] at hd12
        exact dvd_eq (hd12) (by ring)
      have hd6N : (actualLatticeStep q N : ℤ) ∣ 6 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by
        have hd10 := hdvd 0 (N - 1) 1 0 N 0 (by omega) (by omega)
        rw [hV1, hV0N0] at hd10
        exact dvd_eq (dvd_sub hd3L hd10) (by ring)
      have hd2w : (actualLatticeStep q N : ℤ) ∣ 2 * (w : ℤ) := by
        have hds := hdvd 1 (N - 1) 0 0 (N - 1) 1 (by omega) (by omega)
        rw [hVsp, add_sub_cancel_left] at hds
        exact hds
      refine Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (by exact_mod_cast hd3L))
        (Nat.dvd_gcd ?_ (Int.natCast_dvd_natCast.mp (by exact_mod_cast hd2w)))
      refine Int.natCast_dvd_natCast.mp ?_
      push_cast
      exact dvd_eq (hd6N) (by ring)
    · have hh3L : (h : ℤ) ∣ 3 * (L : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
      have hh6N : (h : ℤ) ∣ 6 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by
        have hn : h ∣ 6 * N * (a + c) :=
          dvd_trans (Nat.gcd_dvd_right (3 * L) _) (Nat.gcd_dvd_left (6 * N * (a + c)) _)
        have hz := Int.natCast_dvd_natCast.mpr hn
        push_cast at hz
        exact dvd_eq hz (by ring)
      have hh2w : (h : ℤ) ∣ 2 * (w : ℤ) := by
        have hn : h ∣ 2 * w :=
          dvd_trans (Nat.gcd_dvd_right (3 * L) _) (Nat.gcd_dvd_right (6 * N * (a + c)) _)
        exact_mod_cast hn
      refine dvd_actualLatticeStep_of_modEq q N h (3 * (N : ℤ) * ((a : ℤ) + (c : ℤ))) ?_
      intro x hx
      have hsum3 : x 0 + x 1 + x 2 = N := (Fin.sum_univ_three x).symm.trans hx
      by_cases hxN : x 1 = N
      · have hxeq : x = vec3 0 N 0 := by
          ext i; fin_cases i <;> dsimp [vec3] <;> omega
        rw [hxeq, hV0N0, sub_self]
        exact dvd_zero _
      · by_cases hxsp : x 1 = N - 1 ∧ x 2 = 0
        · have hxeq : x = vec3 1 (N - 1) 0 := by
            ext i; fin_cases i <;> dsimp [vec3] <;> omega
          rw [hxeq, hVsp, hV1]
          have heq : 3 * (L : ℤ) - 3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) + 2 * (w : ℤ) -
              3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) =
              (3 * (L : ℤ) - 6 * (N : ℤ) * ((a : ℤ) + (c : ℤ))) + 2 * (w : ℤ) := by ring
          rw [heq]
          exact dvd_add (dvd_sub hh3L hh6N) hh2w
        · have hx1le : x 1 ≤ N - 1 := by omega
          have hx21 : -((N : ℤ) - 2) ≤ (x 2 : ℤ) - (x 1 : ℤ) := by omega
          have hx10 : (x 1 : ℤ) - (x 0 : ℤ) ≤ (N : ℤ) - 1 := by omega
          have hb1 : (L : ℤ) * ((x 1 : ℤ) - (x 0 : ℤ)) ≤ ((N : ℤ) - 1) * (L : ℤ) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hx10 (le_of_lt hLposz)
          have hb2 : -(((N : ℤ) - 2) * (L : ℤ)) ≤ (L : ℤ) * ((x 2 : ℤ) - (x 1 : ℤ)) := by
            have := mul_le_mul_of_nonneg_left hx21 (le_of_lt hLposz)
            linarith [show (L : ℤ) * -((N : ℤ) - 2) = -(((N : ℤ) - 2) * (L : ℤ)) by ring]
          have hb' := hbranch x hx (by linarith) (by linarith)
          rw [hb']
          have heq : 3 * (L : ℤ) * ((N : ℤ) - (x 1 : ℤ)) - 3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) -
              3 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) =
              (3 * (L : ℤ)) * ((N : ℤ) - (x 1 : ℤ)) - 6 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by ring
          rw [heq]
          exact dvd_sub (dvd_mul_of_dvd_left hh3L _) hh6N
  · exact actualLatticeStep_three_reg3 q hq hord hN hA hB
/-- Exact three-regime closed form for the support-lattice step `H(q, N)` on `n = 3` cells for
every positive profile `q` and every sample size `N >= 3`, together with non-degeneracy of the
support and the `{s, 3 * s}` dichotomy in the one-sided intermediate regime. -/
theorem actualLatticeStep_eq_three {q : Fin 3 → ℕ} (hq : ∀ i : Fin 3, 0 < q i)
    {N : ℕ} (hN : 3 ≤ N) :
    2 ≤ (scaledDTVSupport q N).card ∧
      actualLatticeStep q N = closedFormStepThree q N ∧
      (((N - 1) * profileSum q + N * min (q 0) (q 2) < N * q 1 ∧
          (N - 2) * profileSum q + N * max (q 0) (q 2) < N * q 1 ∧
          N * q 1 ≤ (N - 1) * profileSum q + N * max (q 0) (q 2)) →
        actualLatticeStep q N = asymptoticLatticeStep q N ∨
          actualLatticeStep q N = 3 * asymptoticLatticeStep q N) := by
  have heq : actualLatticeStep q N = closedFormStepThree q N := by
    rcases le_total (q 0) (q 2) with hle | hle
    · exact actualLatticeStep_three_ord q hq hle hN
    · have hrev := actualLatticeStep_three_ord (revVec q) (fun i => hq i.rev) hle hN
      rw [actualLatticeStep_revVec] at hrev
      have h0 : revVec q 0 = q 2 := rfl
      have h1 : revVec q 1 = q 1 := rfl
      have h2 : revVec q 2 = q 0 := rfl
      simp only [closedFormStepThree, profileSum_revVec, asymptoticLatticeStep_revVec,
        h0, h1, h2, min_comm (q 2) (q 0), max_comm (q 2) (q 0)] at hrev
      exact hrev
  have hLpos : 0 < profileSum q := profileSum_pos (by omega) hq
  have hpos : 0 < actualLatticeStep q N := by
    rw [heq]
    dsimp only [closedFormStepThree]
    split_ifs
    · exact Nat.mul_pos (by omega) (Nat.gcd_pos_of_pos_left _ hLpos)
    · exact Nat.gcd_pos_of_pos_left _ (by omega)
    · exact (asymptoticLatticeStep_eq_gcd (by omega) hq N).2
  refine ⟨(actualLatticeStep_pos_iff q N).mp hpos, heq, ?_⟩
  rintro ⟨h1, h2, h3⟩
  set L := profileSum q
  set a := min (q 0) (q 2)
  set c := max (q 0) (q 2)
  set s := asymptoticLatticeStep q N
  have hsH : s ∣ actualLatticeStep q N := asymptoticLatticeStep_dvd_actualLatticeStep (by omega) q N
  have hH3s : actualLatticeStep q N ∣ 3 * s := by
    rw [heq]
    dsimp only [closedFormStepThree]
    rw [if_neg (show ¬ (N - 1) * L + N * c < N * q 1 by omega), if_pos ⟨h1, h2⟩]
    set H := Nat.gcd (3 * L) (Nat.gcd (6 * N * (a + c)) (2 * ((N - 1) * L + N * c - N * q 1)))
    have hH3L : (H : ℤ) ∣ 3 * (L : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hH6N : (H : ℤ) ∣ 6 * (N : ℤ) * ((a : ℤ) + (c : ℤ)) := by
      have hn : H ∣ 6 * N * (a + c) :=
        dvd_trans (Nat.gcd_dvd_right (3 * L) _) (Nat.gcd_dvd_left (6 * N * (a + c)) _)
      have hz := Int.natCast_dvd_natCast.mpr hn
      push_cast at hz
      exact dvd_eq hz (by ring)
    have hH2w : (H : ℤ) ∣
        2 * (((N : ℤ) - 1) * (L : ℤ) + (N : ℤ) * (c : ℤ) - (N : ℤ) * (q 1 : ℤ)) := by
      have hn : H ∣ 2 * ((N - 1) * L + N * c - N * q 1) :=
        dvd_trans (Nat.gcd_dvd_right (3 * L) _) (Nat.gcd_dvd_right (6 * N * (a + c)) _)
      zify [h3, show 1 ≤ N by omega] at hn
      exact_mod_cast hn
    have hLsum : (L : ℤ) = (a : ℤ) + (q 1 : ℤ) + (c : ℤ) := by
      have hL3 : L = q 0 + q 1 + q 2 := profileSum_three q
      have hac : a + c = q 0 + q 2 := min_add_max (q 0) (q 2)
      omega
    have hH6dc : (H : ℤ) ∣ 3 * (2 * (N : ℤ) * ((c : ℤ) - (q 1 : ℤ))) := by
      have hsub := dvd_sub (dvd_mul_of_dvd_right hH2w 3)
        (dvd_mul_of_dvd_right hH3L (2 * ((N : ℤ) - 1)))
      exact dvd_eq hsub (by ring)
    have hH6da : (H : ℤ) ∣ 3 * (2 * (N : ℤ) * ((q 1 : ℤ) - (a : ℤ))) := by
      have : 3 * (2 * (N : ℤ) * ((q 1 : ℤ) - (a : ℤ))) =
          4 * (N : ℤ) * (3 * (L : ℤ)) - 3 * (6 * (N : ℤ) * ((a : ℤ) + (c : ℤ))) +
            3 * (2 * (N : ℤ) * ((c : ℤ) - (q 1 : ℤ))) := by
        rw [hLsum]; ring
      rw [this]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hH3L _) (dvd_mul_of_dvd_right hH6N 3)) hH6dc
    have hH6e : H ∣ 3 * (2 * N * edgeDiffGcd q) := by
      have hd0 : H ∣ 3 * (2 * N) * ((q 1 : ℤ) - (q 0 : ℤ)).natAbs := by
        rcases le_total (q 0) (q 2) with hle | hle
        · have ha0 : a = q 0 := Nat.min_eq_left hle
          have hz : (H : ℤ) ∣ (3 * (2 * (N : ℤ))) * ((q 1 : ℤ) - (q 0 : ℤ)) := by
            rw [← ha0]; exact dvd_eq hH6da (by ring)
          have hn := Int.natCast_dvd.mp hz
          rwa [Int.natAbs_mul, show (3 * (2 * (N : ℤ))).natAbs = 3 * (2 * N) by omega] at hn
        · have hc0 : c = q 0 := Nat.max_eq_left hle
          have hz : (H : ℤ) ∣ (3 * (2 * (N : ℤ))) * ((q 1 : ℤ) - (q 0 : ℤ)) := by
            rw [← hc0]; exact dvd_eq hH6dc.neg_right (by ring)
          have hn := Int.natCast_dvd.mp hz
          rwa [Int.natAbs_mul, show (3 * (2 * (N : ℤ))).natAbs = 3 * (2 * N) by omega] at hn
      have hd1 : H ∣ 3 * (2 * N) * ((q 2 : ℤ) - (q 1 : ℤ)).natAbs := by
        rcases le_total (q 0) (q 2) with hle | hle
        · have hc2 : c = q 2 := Nat.max_eq_right hle
          have hz : (H : ℤ) ∣ (3 * (2 * (N : ℤ))) * ((q 2 : ℤ) - (q 1 : ℤ)) := by
            rw [← hc2]; exact dvd_eq hH6dc (by ring)
          have hn := Int.natCast_dvd.mp hz
          rwa [Int.natAbs_mul, show (3 * (2 * (N : ℤ))).natAbs = 3 * (2 * N) by omega] at hn
        · have ha2 : a = q 2 := Nat.min_eq_right hle
          have hz : (H : ℤ) ∣ (3 * (2 * (N : ℤ))) * ((q 2 : ℤ) - (q 1 : ℤ)) := by
            rw [← ha2]; exact dvd_eq hH6da.neg_right (by ring)
          have hn := Int.natCast_dvd.mp hz
          rwa [Int.natAbs_mul, show (3 * (2 * (N : ℤ))).natAbs = 3 * (2 * N) by omega] at hn
      have hgcd : H ∣ (Finset.univ : Finset (Fin (3 - 1))).gcd
          (fun j => 3 * (2 * N) *
            ((q ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
              (q ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le 3 1)⟩ : ℤ)).natAbs) := by
        refine Finset.dvd_gcd fun j _ => ?_
        fin_cases j
        · exact hd0
        · exact hd1
      rw [Finset.gcd_mul_left, normalize_eq] at hgcd
      unfold edgeDiffGcd
      simpa only [mul_assoc] using hgcd
    rw [show s = Nat.gcd L (2 * N * edgeDiffGcd q) from
      (asymptoticLatticeStep_eq_gcd (by omega) hq N).1, ← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hH6e
  obtain ⟨k, hk⟩ := hsH
  have hspos : 0 < s := (asymptoticLatticeStep_eq_gcd (by omega) hq N).2
  have hk3 : k ∣ 3 := by
    rw [hk] at hH3s
    rw [mul_comm 3 s] at hH3s
    exact (Nat.mul_dvd_mul_iff_left hspos).mp hH3s
  rcases (Nat.dvd_prime Nat.prime_three).mp hk3 with rfl | rfl
  · left; rw [hk, mul_one]
  · right; rw [hk, mul_comm]

/-! ### Complete two-regime unique-interior-spike formula for `n >= 4` and `N >= 3` -/

private def spikeVec {n : ℕ} (i : Fin n) (a : ℕ) : Fin n → ℕ :=
  fun k => if k = i then a else 0

private def pairVec {n : ℕ} (i j : Fin n) (a b : ℕ) : Fin n → ℕ :=
  fun k => (if k = i then a else 0) + (if k = j then b else 0)

private lemma sum_spikeVec {n : ℕ} (i : Fin n) (a : ℕ) :
    Finset.univ.sum (spikeVec i a) = a := by
  unfold spikeVec; simp

private lemma sum_pairVec {n : ℕ} (i j : Fin n) (a b : ℕ) :
    Finset.univ.sum (pairVec i j a b) = a + b := by
  unfold pairVec; simp [Finset.sum_add_distrib]

private lemma pairVec_apply_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : ℕ) :
    pairVec i j a b i = a ∧ pairVec i j a b j = b ∧
      ∀ k : Fin n, k ≠ i → k ≠ j → pairVec i j a b k = 0 := by
  refine ⟨by simp [pairVec, hij], by simp [pairVec, hij.symm], fun k hki hkj => ?_⟩
  simp [pairVec, hki, hkj]

private lemma sum_sub_eq_of_eq_off {α : Type*} (s t : Finset α) (f g : α → ℤ)
    (ht : t ⊆ s) (heq : ∀ x ∈ s, x ∉ t → f x = g x) :
    s.sum f - s.sum g = t.sum (fun x => f x - g x) := by
  rw [← Finset.sum_sub_distrib]
  symm
  exact Finset.sum_subset ht fun x hxs hxt => sub_eq_zero.mpr (heq x hxs hxt)

private lemma sub_adjacent_change {n : ℕ} (q : Fin n → ℕ) (N : ℕ) (x y : Fin n → ℕ)
    (s : Finset (Fin (n - 1)))
    (hoff : ∀ k : Fin (n - 1), k ∉ s → edgeInt q N x k = edgeInt q N y k) :
    (scaledDTV q N x : ℤ) - (scaledDTV q N y : ℤ) =
      s.sum (fun k => |edgeInt q N x k| - |edgeInt q N y k|) := by
  rw [scaledDTV_cast_int, scaledDTV_cast_int]
  exact sum_sub_eq_of_eq_off Finset.univ s _ _ (Finset.subset_univ s)
    (fun k _ hks => congrArg abs (hoff k hks))

private lemma actualLatticeStep_dvd_profileSum_ord {n : ℕ} (hn : 4 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ i : Fin n, 0 < q i) (hord : q ⟨0, by omega⟩ ≤ q ⟨n - 1, by omega⟩)
    {N : ℕ} (hN : 3 ≤ N) :
    (actualLatticeStep q N : ℤ) ∣ (profileSum q : ℤ) := by
  set L := profileSum q
  set H := actualLatticeStep q N
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  let iprev : Fin n := ⟨n - 2, by omega⟩
  let e0 : Fin (n - 1) := ⟨0, by omega⟩
  let e1 : Fin (n - 1) := ⟨1, by omega⟩
  let elast : Fin (n - 1) := ⟨n - 2, by omega⟩
  have h2q0 : 2 * q i0 < L := by
    have hne : i0 ≠ ilast := fun h => by
      have := congrArg Fin.val h; dsimp [i0, ilast] at this; omega
    have := add_lt_profileSum (by omega) hq hne
    change q i0 + q ilast < L at this
    change q i0 ≤ q ilast at hord
    omega
  have hq_pos : ∀ i : Fin n, 0 < (q i : ℤ) := fun i => Nat.cast_pos.mpr (hq i)
  have hq_lt : ∀ i : Fin n, (q i : ℤ) < (L : ℤ) := fun i => by
    have hne : ∃ j : Fin n, i ≠ j :=
      ⟨if i.1 = 0 then i1 else i0, by
        intro h; have := congrArg Fin.val h; split_ifs at this <;> simp_all [i0, i1]⟩
    obtain ⟨j, hij⟩ := hne
    have := add_lt_profileSum (by omega) hq hij
    have := hq j
    omega
  by_cases h12 : q i1 ≤ q i2
  · by_cases hsm : (N : ℤ) * ((q i0 : ℤ) - (q i1 : ℤ)) ≤ ((N : ℤ) - 2) * (L : ℤ)
    · set x := spikeVec i0 N
      set y := pairVec i0 i1 (N - 1) 1
      have hd := actualLatticeStep_dvd_sub q N (sum_spikeVec i0 N)
        ((sum_pairVec i0 i1 (N - 1) 1).trans (by omega))
      have hdiff : (scaledDTV q N x : ℤ) - (scaledDTV q N y : ℤ) = (L : ℤ) := by
        rw [sub_adjacent_change q N x y {e0, e1}]
        · rw [Finset.sum_pair (fun h => by have := congrArg Fin.val h; simp [e0, e1] at this)]
          have hx0 : edgeInt q N x e0 =
              -(N : ℤ) * (L : ℤ) - (N : ℤ) * ((q i1 : ℤ) - (q i0 : ℤ)) := by
            simp [edgeInt, x, spikeVec, e0, i0, i1, L]; ring
          have hy0 : edgeInt q N y e0 =
              -((N : ℤ) - 2) * (L : ℤ) - (N : ℤ) * ((q i1 : ℤ) - (q i0 : ℤ)) := by
            have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
            simp [edgeInt, y, pairVec, e0, i0, i1, Fin.ext_iff, hN1]
            ring
          have hx1 : edgeInt q N x e1 = -(N : ℤ) * ((q i2 : ℤ) - (q i1 : ℤ)) := by
            simp [edgeInt, x, spikeVec, e1, i0, i1, i2, Fin.ext_iff]
          have hy1 : edgeInt q N y e1 = -(L : ℤ) - (N : ℤ) * ((q i2 : ℤ) - (q i1 : ℤ)) := by
            simp [edgeInt, y, pairVec, e1, i0, i1, i2, L, Fin.ext_iff]
          have hq0lt := hq_lt i0
          have hq1pos := hq_pos i1
          have h12z : (q i1 : ℤ) ≤ (q i2 : ℤ) := by exact_mod_cast h12
          rw [hx0, hy0, hx1, hy1,
            abs_of_nonpos (by nlinarith), abs_of_nonpos (by linarith),
            abs_of_nonpos (by nlinarith), abs_of_nonpos (by nlinarith)]
          ring
        · intro k hk
          have hk0 : k.1 ≠ 0 := fun h => hk (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
          have hk1 : k.1 ≠ 1 := fun h =>
            hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
          simp only [edgeInt, x, y, spikeVec, pairVec, Fin.ext_iff, i0, i1]
          have : k.1 + 1 ≠ 0 ∧ k.1 + 1 ≠ 1 := by omega
          simp [hk0, hk1]
      rwa [hdiff] at hd
    · push Not at hsm
      have h2q0z : 2 * (q i0 : ℤ) < (L : ℤ) := by exact_mod_cast h2q0
      have hq1pos := hq_pos i1
      have hN3 : N = 3 := by nlinarith
      subst hN3
      have hgt3 : (L : ℤ) < 3 * ((q i0 : ℤ) - (q i1 : ℤ)) := by push_cast at hsm; linarith
      have hlt3 : 3 * ((q i0 : ℤ) - (q i1 : ℤ)) < 2 * (L : ℤ) := by linarith
      have h12z : (q i1 : ℤ) ≤ (q i2 : ℤ) := by exact_mod_cast h12
      have hd3L : (H : ℤ) ∣ 3 * (L : ℤ) := by
        set u := pairVec i0 i1 1 2
        set v := pairVec i0 i1 2 1
        have hd := actualLatticeStep_dvd_sub q 3
          ((sum_pairVec i0 i1 1 2).trans rfl) ((sum_pairVec i0 i1 2 1).trans rfl)
        have hdiff : (scaledDTV q 3 u : ℤ) - (scaledDTV q 3 v : ℤ) = 3 * (L : ℤ) := by
          rw [sub_adjacent_change q 3 u v {e0, e1}]
          · rw [Finset.sum_pair (fun h => by have := congrArg Fin.val h; simp [e0, e1] at this)]
            have hu0 : edgeInt q 3 u e0 = (L : ℤ) + 3 * ((q i0 : ℤ) - (q i1 : ℤ)) := by
              simp [edgeInt, u, pairVec, e0, i0, i1, L, Fin.ext_iff]; ring
            have hv0 : edgeInt q 3 v e0 = -(L : ℤ) + 3 * ((q i0 : ℤ) - (q i1 : ℤ)) := by
              simp [edgeInt, v, pairVec, e0, i0, i1, L, Fin.ext_iff]; ring
            have hu1 : edgeInt q 3 u e1 = -2 * (L : ℤ) - 3 * ((q i2 : ℤ) - (q i1 : ℤ)) := by
              simp [edgeInt, u, pairVec, e1, i0, i1, i2, L, Fin.ext_iff]; ring
            have hv1 : edgeInt q 3 v e1 = -(L : ℤ) - 3 * ((q i2 : ℤ) - (q i1 : ℤ)) := by
              simp [edgeInt, v, pairVec, e1, i0, i1, i2, L, Fin.ext_iff]
            rw [hu0, hv0, hu1, hv1,
              abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
              abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
            ring
          · intro k hk
            have hk0 : k.1 ≠ 0 := fun h => hk (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
            have hk1 : k.1 ≠ 1 := fun h =>
              hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
            simp only [edgeInt, u, v, pairVec, Fin.ext_iff, i0, i1]
            have : k.1 + 1 ≠ 0 ∧ k.1 + 1 ≠ 1 := by omega
            simp [hk0, hk1]
        rwa [hdiff] at hd
      have hlast_gt : (q iprev : ℤ) < (q ilast : ℤ) := by
        have hsum3 : q i0 + q iprev + q ilast < L := by
          have hsub : ({i0, i1, iprev, ilast} : Finset (Fin n)) ⊆ Finset.univ :=
            Finset.subset_univ _
          have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => Nat.zero_le (q m))
          have h01 : i0 ∉ ({i1, iprev, ilast} : Finset (Fin n)) := by
            simp [Fin.ext_iff, i0, i1, iprev, ilast]; omega
          have h12' : i1 ∉ ({iprev, ilast} : Finset (Fin n)) := by
            simp [Fin.ext_iff, i1, iprev, ilast]; omega
          have h23 : iprev ∉ ({ilast} : Finset (Fin n)) := by
            simp [Fin.ext_iff, iprev, ilast]; omega
          rw [Finset.sum_insert h01, Finset.sum_insert h12', Finset.sum_insert h23,
            Finset.sum_singleton] at hs
          have := hq i1
          have hs' : q i0 + (q i1 + (q iprev + q ilast)) ≤ L := hs
          omega
        have hordz : (q i0 : ℤ) ≤ (q ilast : ℤ) := by exact_mod_cast hord
        have hsum3z : (q i0 : ℤ) + (q iprev : ℤ) + (q ilast : ℤ) < (L : ℤ) := by
          exact_mod_cast hsum3
        linarith
      have hd2L : (H : ℤ) ∣ 2 * (L : ℤ) := by
        by_cases hlast : (L : ℤ) ≤ 3 * ((q ilast : ℤ) - (q iprev : ℤ))
        · set u := spikeVec i0 3
          set v := pairVec i0 ilast 2 1
          have hd := actualLatticeStep_dvd_sub q 3 (sum_spikeVec i0 3)
            ((sum_pairVec i0 ilast 2 1).trans rfl)
          have hdiff : (scaledDTV q 3 u : ℤ) - (scaledDTV q 3 v : ℤ) = 2 * (L : ℤ) := by
            rw [sub_adjacent_change q 3 u v {e0, elast}]
            · have he0l : e0 ≠ elast := fun h => by
                have := congrArg Fin.val h; dsimp [e0, elast] at this; omega
              rw [Finset.sum_pair he0l]
              have hu0 : edgeInt q 3 u e0 = -3 * (L : ℤ) + 3 * ((q i0 : ℤ) - (q i1 : ℤ)) := by
                simp [edgeInt, u, spikeVec, e0, i0, i1, L]; ring
              have hv0 : edgeInt q 3 v e0 = -2 * (L : ℤ) + 3 * ((q i0 : ℤ) - (q i1 : ℤ)) := by
                have h0l : (0 : ℕ) ≠ n - 1 := by omega
                have h1l : (1 : ℕ) ≠ n - 1 := by omega
                simp [edgeInt, v, pairVec, e0, i0, i1, ilast, L, Fin.ext_iff, h0l, h1l]; ring
              have hul : edgeInt q 3 u elast = -3 * ((q ilast : ℤ) - (q iprev : ℤ)) := by
                have h1 : n - 2 + 1 = n - 1 := by omega
                have h2 : n - 2 ≠ 0 := by omega
                have h3 : n - 1 ≠ 0 := by omega
                simp [edgeInt, u, spikeVec, elast, i0, iprev, ilast, Fin.ext_iff, h1, h2, h3]
              have hvl : edgeInt q 3 v elast = (L : ℤ) - 3 * ((q ilast : ℤ) - (q iprev : ℤ)) := by
                have h1 : n - 2 + 1 = n - 1 := by omega
                have h2 : n - 2 ≠ 0 := by omega
                have h3 : n - 1 ≠ 0 := by omega
                have h4 : n - 2 ≠ n - 1 := by omega
                simp [edgeInt, v, pairVec, elast, i0, iprev, ilast, L, Fin.ext_iff,
                  h1, h2, h3, h4]
              rw [hu0, hv0, hul, hvl,
                abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
                abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
              ring
            · intro k hk
              have hk0 : k.1 ≠ 0 := fun h => hk (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
              have hkl : k.1 ≠ n - 2 := fun h =>
                hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
              have h1 : k.1 + 1 ≠ 0 := by omega
              have h2 : k.1 + 1 ≠ n - 1 := by have := k.2; omega
              have h3 : k.1 ≠ n - 1 := by have := k.2; omega
              simp [edgeInt, u, v, spikeVec, pairVec, i0, ilast, Fin.ext_iff,
                hk0, h2, h3]
          rwa [hdiff] at hd
        · push Not at hlast
          set u := spikeVec ilast 3
          set v := pairVec i0 ilast 1 2
          have hd := actualLatticeStep_dvd_sub q 3 (sum_spikeVec ilast 3)
            ((sum_pairVec i0 ilast 1 2).trans rfl)
          have hdiff : (scaledDTV q 3 u : ℤ) - (scaledDTV q 3 v : ℤ) = 2 * (L : ℤ) := by
            rw [sub_adjacent_change q 3 u v {e0, elast}]
            · have he0l : e0 ≠ elast := fun h => by
                have := congrArg Fin.val h; dsimp [e0, elast] at this; omega
              rw [Finset.sum_pair he0l]
              have h0l : (0 : ℕ) ≠ n - 1 := by omega
              have h1l : (1 : ℕ) ≠ n - 1 := by omega
              have hu0 : edgeInt q 3 u e0 = 3 * ((q i0 : ℤ) - (q i1 : ℤ)) := by
                simp [edgeInt, u, spikeVec, e0, i0, i1, ilast, Fin.ext_iff, h0l, h1l]; ring
              have hv0 : edgeInt q 3 v e0 = -(L : ℤ) + 3 * ((q i0 : ℤ) - (q i1 : ℤ)) := by
                simp [edgeInt, v, pairVec, e0, i0, i1, ilast, L, Fin.ext_iff, h0l, h1l]; ring
              have h1 : n - 2 + 1 = n - 1 := by omega
              have h2 : n - 2 ≠ 0 := by omega
              have h3 : n - 1 ≠ 0 := by omega
              have h4 : n - 2 ≠ n - 1 := by omega
              have hul : edgeInt q 3 u elast =
                  3 * (L : ℤ) - 3 * ((q ilast : ℤ) - (q iprev : ℤ)) := by
                simp [edgeInt, u, spikeVec, elast, iprev, ilast, L, Fin.ext_iff, h1, h4]; ring
              have hvl : edgeInt q 3 v elast =
                  2 * (L : ℤ) - 3 * ((q ilast : ℤ) - (q iprev : ℤ)) := by
                simp [edgeInt, v, pairVec, elast, i0, iprev, ilast, L, Fin.ext_iff,
                  h1, h2, h3, h4]; ring
              rw [hu0, hv0, hul, hvl,
                abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
                abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
              ring
            · intro k hk
              have hk0 : k.1 ≠ 0 := fun h => hk (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
              have hkl : k.1 ≠ n - 2 := fun h =>
                hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
              have h1 : k.1 + 1 ≠ 0 := by omega
              have h2 : k.1 + 1 ≠ n - 1 := by have := k.2; omega
              have h3 : k.1 ≠ n - 1 := by have := k.2; omega
              simp [edgeInt, u, v, spikeVec, pairVec, i0, ilast, Fin.ext_iff,
                hk0, h2, h3]
          rwa [hdiff] at hd
      exact dvd_eq (dvd_sub hd3L hd2L) (by ring)
  · have h21 : q i2 < q i1 := Nat.lt_of_not_le h12
    by_cases hval : ∃ r : Fin n, ∃ hr : r.1 + 1 < n, 2 ≤ r.1 ∧
        q r < q ⟨r.1 - 1, by omega⟩ ∧ q r ≤ q ⟨r.1 + 1, hr⟩
    · obtain ⟨⟨r, _⟩, hr, hr2, hrprev, hrnext⟩ := hval
      dsimp only at hr hr2 hrprev hrnext
      let ir : Fin n := ⟨r, by omega⟩
      let erm1 : Fin (n - 1) := ⟨r - 1, by omega⟩
      let er : Fin (n - 1) := ⟨r, by omega⟩
      set u := pairVec i0 ir (N - 1) 1
      set v := spikeVec i0 N
      have hd := actualLatticeStep_dvd_sub q N
        ((sum_pairVec i0 ir (N - 1) 1).trans (by omega)) (sum_spikeVec i0 N)
      have hdiff : (scaledDTV q N u : ℤ) - (scaledDTV q N v : ℤ) = (L : ℤ) := by
        rw [sub_adjacent_change q N u v {e0, erm1, er}]
        · have h01 : e0 ∉ ({erm1, er} : Finset (Fin (n - 1))) := by
            simp [Fin.ext_iff, e0, erm1, er]; omega
          have h12' : erm1 ∉ ({er} : Finset (Fin (n - 1))) := by
            simp [Fin.ext_iff, erm1, er]; omega
          rw [Finset.sum_insert h01, Finset.sum_insert h12', Finset.sum_singleton]
          have h0r : (0 : ℕ) ≠ r := by omega
          have h1r : (1 : ℕ) ≠ r := by omega
          have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
          have hu0 : edgeInt q N u e0 =
              -((N : ℤ) - 1) * (L : ℤ) - (N : ℤ) * ((q i1 : ℤ) - (q i0 : ℤ)) := by
            simp [edgeInt, u, pairVec, e0, i0, i1, ir, L, Fin.ext_iff, h0r, h1r, hN1]; ring
          have hv0 : edgeInt q N v e0 =
              -(N : ℤ) * (L : ℤ) - (N : ℤ) * ((q i1 : ℤ) - (q i0 : ℤ)) := by
            simp [edgeInt, v, spikeVec, e0, i0, i1, L]; ring
          have hrm1add : r - 1 + 1 = r := by omega
          have hrm1ne0 : r - 1 ≠ 0 := by omega
          have hrm1ner : r - 1 ≠ r := by omega
          have hrp1ne0 : r + 1 ≠ 0 := by omega
          have hrp1ner : r + 1 ≠ r := by omega
          have hurm1 : edgeInt q N u erm1 =
              (L : ℤ) + (N : ℤ) * ((q ⟨r - 1, by omega⟩ : ℤ) - (q ir : ℤ)) := by
            simp [edgeInt, u, pairVec, erm1, i0, ir, L, Fin.ext_iff,
              hrm1add, hrm1ne0, hrm1ner, h0r.symm]; ring
          have hvrm1 : edgeInt q N v erm1 =
              (N : ℤ) * ((q ⟨r - 1, by omega⟩ : ℤ) - (q ir : ℤ)) := by
            simp [edgeInt, v, spikeVec, erm1, i0, ir, Fin.ext_iff,
              hrm1add, hrm1ne0, h0r.symm]; ring
          have hur : edgeInt q N u er =
              -(L : ℤ) - (N : ℤ) * ((q ⟨r + 1, hr⟩ : ℤ) - (q ir : ℤ)) := by
            simp [edgeInt, u, pairVec, er, i0, ir, L, Fin.ext_iff,
              h0r.symm]
          have hvr : edgeInt q N v er =
              -(N : ℤ) * ((q ⟨r + 1, hr⟩ : ℤ) - (q ir : ℤ)) := by
            simp [edgeInt, v, spikeVec, er, i0, ir, Fin.ext_iff,
              h0r.symm]
          have h2q0z : 2 * (q i0 : ℤ) < (L : ℤ) := by exact_mod_cast h2q0
          have hq1pos := hq_pos i1
          have hNz : (3 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
          have hrpz : (q ir : ℤ) < (q ⟨r - 1, by omega⟩ : ℤ) := by exact_mod_cast hrprev
          have hrnz : (q ir : ℤ) ≤ (q ⟨r + 1, hr⟩ : ℤ) := by exact_mod_cast hrnext
          have hLpos : 0 < (L : ℤ) := by omega
          have hmul1 : (N : ℤ) * ((q i0 : ℤ) - (q i1 : ℤ)) < ((N : ℤ) - 1) * (L : ℤ) := by
            nlinarith
          have hmul2 : 0 < (N : ℤ) * ((q ⟨r - 1, by omega⟩ : ℤ) - (q ir : ℤ)) :=
            mul_pos (by linarith) (by linarith)
          have hmul3 : 0 ≤ (N : ℤ) * ((q ⟨r + 1, hr⟩ : ℤ) - (q ir : ℤ)) :=
            mul_nonneg (by linarith) (by linarith)
          rw [hu0, hv0, hurm1, hvrm1, hur, hvr,
            abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
            abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
            abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          ring
        · intro k hk
          have hk0 : k.1 ≠ 0 := fun h => hk (by simp [Fin.ext_iff, e0, h])
          have hkrm1 : k.1 ≠ r - 1 := fun h => hk (by simp [Fin.ext_iff, erm1, h])
          have hkr : k.1 ≠ r := fun h => hk (by simp [Fin.ext_iff, er, h])
          have h1 : k.1 + 1 ≠ 0 := by omega
          have h2 : k.1 + 1 ≠ r := by omega
          simp [edgeInt, u, v, pairVec, spikeVec, i0, ir, Fin.ext_iff, hk0, hkr, h2]
      rwa [hdiff] at hd
    · have hdec : ∀ m : ℕ, (hm : m < n) → 2 ≤ m →
          q ⟨m, hm⟩ < q ⟨m - 1, by omega⟩ := by
        intro m hm hm2
        induction m with
        | zero => omega
        | succ t ih =>
            by_cases ht1 : t = 1
            · subst ht1; exact h21
            · have ht2 : 2 ≤ t := by omega
              have hprev := ih (by omega) ht2
              by_contra hle
              exact hval ⟨⟨t, by omega⟩, hm, ht2, hprev, Nat.le_of_not_lt hle⟩
      have hlast1 : q ilast < q iprev := hdec (n - 1) (by omega) (by omega)
      have hlast2 : q iprev < q ⟨n - 3, by omega⟩ := hdec (n - 2) (by omega) (by omega)
      set em2 : Fin (n - 1) := ⟨n - 3, by omega⟩
      set u := spikeVec ilast N
      set v := pairVec ilast iprev (N - 1) 1
      have hd := actualLatticeStep_dvd_sub q N (sum_spikeVec ilast N)
        ((sum_pairVec ilast iprev (N - 1) 1).trans (by omega))
      have hdiff : (scaledDTV q N u : ℤ) - (scaledDTV q N v : ℤ) = (L : ℤ) := by
        rw [sub_adjacent_change q N u v {em2, elast}]
        · have heml : em2 ≠ elast := fun h => by
            have := congrArg Fin.val h; dsimp [em2, elast] at this; omega
          rw [Finset.sum_pair heml]
          have ha1 : n - 3 + 1 = n - 2 := by omega
          have ha2 : n - 2 + 1 = n - 1 := by omega
          have hb1 : n - 3 ≠ n - 1 := by omega
          have hb2 : n - 3 ≠ n - 2 := by omega
          have hb3 : n - 2 ≠ n - 1 := by omega
          have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
          have hum2 : edgeInt q N u em2 =
              (N : ℤ) * ((q ⟨n - 3, by omega⟩ : ℤ) - (q iprev : ℤ)) := by
            simp [edgeInt, u, spikeVec, em2, iprev, ilast, Fin.ext_iff, ha1, hb1, hb3]; ring
          have hvm2 : edgeInt q N v em2 =
              (L : ℤ) + (N : ℤ) * ((q ⟨n - 3, by omega⟩ : ℤ) - (q iprev : ℤ)) := by
            simp [edgeInt, v, pairVec, em2, iprev, ilast, L, Fin.ext_iff,
              ha1, hb1, hb2, hb3]; ring
          have hul : edgeInt q N u elast =
              (N : ℤ) * (L : ℤ) + (N : ℤ) * ((q iprev : ℤ) - (q ilast : ℤ)) := by
            simp [edgeInt, u, spikeVec, elast, iprev, ilast, L, Fin.ext_iff, ha2, hb3]; ring
          have hvl : edgeInt q N v elast =
              ((N : ℤ) - 2) * (L : ℤ) + (N : ℤ) * ((q iprev : ℤ) - (q ilast : ℤ)) := by
            simp [edgeInt, v, pairVec, elast, iprev, ilast, L, Fin.ext_iff,
              ha2, hb3, hb3.symm, hN1]; ring
          have hl1z : (q ilast : ℤ) < (q iprev : ℤ) := by exact_mod_cast hlast1
          have hl2z : (q iprev : ℤ) < (q ⟨n - 3, by omega⟩ : ℤ) := by exact_mod_cast hlast2
          have hLpos : 0 < (L : ℤ) := by have := hq_pos i0; have := hq_lt i0; omega
          have hNz : (3 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
          have hN0 : (0 : ℤ) ≤ (N : ℤ) := by linarith
          have hN2 : (0 : ℤ) ≤ (N : ℤ) - 2 := by linarith
          have hd1 : (0 : ℤ) ≤ (N : ℤ) * ((q ⟨n - 3, by omega⟩ : ℤ) - (q iprev : ℤ)) :=
            mul_nonneg hN0 (by linarith)
          have hd2 : (0 : ℤ) ≤ (N : ℤ) * ((q iprev : ℤ) - (q ilast : ℤ)) :=
            mul_nonneg hN0 (by linarith)
          rw [hum2, hvm2, hul, hvl,
            abs_of_nonneg hd1, abs_of_nonneg (by linarith),
            abs_of_nonneg (add_nonneg (mul_nonneg hN0 (le_of_lt hLpos)) hd2),
            abs_of_nonneg (add_nonneg (mul_nonneg hN2 (le_of_lt hLpos)) hd2)]
          ring
        · intro k hk
          have hk1 : k.1 ≠ n - 3 := fun h => hk (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
          have hk2 : k.1 ≠ n - 2 := fun h =>
            hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
          have h1 : k.1 + 1 ≠ n - 2 := by omega
          have h2 : k.1 + 1 ≠ n - 1 := by omega
          have h3 : k.1 ≠ n - 1 := by have := k.2; omega
          have h4 : k.1 ≠ n - 2 := hk2
          simp [edgeInt, u, v, spikeVec, pairVec, iprev, ilast, Fin.ext_iff, h1, h2, h3, h4]
      rwa [hdiff] at hd

private lemma actualLatticeStep_dvd_profileSum {n : ℕ} (hn : 4 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ i : Fin n, 0 < q i) {N : ℕ} (hN : 3 ≤ N) :
    (actualLatticeStep q N : ℤ) ∣ (profileSum q : ℤ) := by
  rcases le_total (q ⟨0, by omega⟩) (q ⟨n - 1, by omega⟩) with hle | hle
  · exact actualLatticeStep_dvd_profileSum_ord hn hq hle hN
  · have hrev : revVec q ⟨0, by omega⟩ ≤ revVec q ⟨n - 1, by omega⟩ := by
      have h0 : (⟨0, by omega⟩ : Fin n).rev = ⟨n - 1, by omega⟩ := by ext; simp [Fin.rev]
      have h1 : (⟨n - 1, by omega⟩ : Fin n).rev = ⟨0, by omega⟩ := by ext; simp [Fin.rev]; omega
      unfold revVec
      rw [h0, h1]
      exact hle
    have hqr : ∀ i : Fin n, 0 < revVec q i := fun i => hq i.rev
    have hd := actualLatticeStep_dvd_profileSum_ord hn hqr hrev hN
    rw [actualLatticeStep_revVec, profileSum_revVec] at hd
    exact hd

private def edgeFlipTerm {n : ℕ} (q : Fin n → ℕ) (N : ℕ) (x : Fin n → ℕ)
    (k : Fin (n - 1)) : ℤ :=
  if 0 < deltaInt q k ∧ 0 < edgeInt q N x k then
    2 * (N : ℤ) * deltaInt q k
  else if deltaInt q k < 0 ∧ edgeInt q N x k < 0 then
    -2 * (N : ℤ) * deltaInt q k
  else
    0

private lemma edgeInt_abs_mod_profileSum {n : ℕ} (q : Fin n → ℕ) (N : ℕ) (x : Fin n → ℕ)
    (k : Fin (n - 1)) :
    (profileSum q : ℤ) ∣
      (|edgeInt q N x k| - ((N : ℤ) * |deltaInt q k| - edgeFlipTerm q N x k)) := by
  set L := (profileSum q : ℤ)
  set d := deltaInt q k
  set dx := (x ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ : ℤ) -
    (x ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le n 1)⟩ : ℤ)
  change L ∣ (|L * dx - (N : ℤ) * d| - ((N : ℤ) * |d| - edgeFlipTerm q N x k))
  dsimp only [edgeFlipTerm]
  change L ∣ (|L * dx - (N : ℤ) * d| -
    ((N : ℤ) * |d| -
      if 0 < d ∧ 0 < L * dx - (N : ℤ) * d then 2 * (N : ℤ) * d
      else if d < 0 ∧ L * dx - (N : ℤ) * d < 0 then -2 * (N : ℤ) * d
      else 0))
  split_ifs with h1 h2
  · rw [abs_of_pos h1.2, abs_of_pos h1.1]
    exact ⟨dx, by ring⟩
  · rw [abs_of_neg h2.2, abs_of_neg h2.1]
    exact ⟨-dx, by ring⟩
  · rcases lt_trichotomy d 0 with hd | hd | hd
    · have hge : 0 ≤ L * dx - (N : ℤ) * d := by
        by_contra hlt; exact h2 ⟨hd, lt_of_not_ge hlt⟩
      rw [abs_of_nonneg hge, abs_of_neg hd]
      exact ⟨dx, by ring⟩
    · rw [hd]
      simp only [mul_zero, sub_zero, abs_zero]
      rcases abs_choice (L * dx) with h | h <;> rw [h]
      · exact ⟨dx, rfl⟩
      · exact ⟨-dx, by ring⟩
    · have hle : L * dx - (N : ℤ) * d ≤ 0 := by
        by_contra hgt; exact h1 ⟨hd, lt_of_not_ge hgt⟩
      rw [abs_of_nonpos hle, abs_of_pos hd]
      exact ⟨-dx, by ring⟩

private def baseConst {n : ℕ} (q : Fin n → ℕ) (N : ℕ) : ℤ :=
  (Finset.univ : Finset (Fin (n - 1))).sum fun k => (N : ℤ) * |deltaInt q k|

private lemma scaledDTV_mod_profileSum {n : ℕ} (q : Fin n → ℕ) (N : ℕ) (x : Fin n → ℕ) :
    (profileSum q : ℤ) ∣
      ((baseConst q N - (scaledDTV q N x : ℤ)) -
        (Finset.univ : Finset (Fin (n - 1))).sum (edgeFlipTerm q N x)) := by
  have hd : (profileSum q : ℤ) ∣
      (Finset.univ : Finset (Fin (n - 1))).sum fun k =>
        |edgeInt q N x k| - ((N : ℤ) * |deltaInt q k| - edgeFlipTerm q N x k) :=
    Finset.dvd_sum fun k _ => edgeInt_abs_mod_profileSum q N x k
  have heq : (Finset.univ : Finset (Fin (n - 1))).sum
      (fun k => |edgeInt q N x k| - ((N : ℤ) * |deltaInt q k| - edgeFlipTerm q N x k)) =
      -((baseConst q N - (scaledDTV q N x : ℤ)) -
        (Finset.univ : Finset (Fin (n - 1))).sum (edgeFlipTerm q N x)) := by
    simp only [scaledDTV_cast_int, baseConst, Finset.sum_sub_distrib]
    ring
  rw [heq, dvd_neg] at hd
  exact hd

private def betaTerm {n : ℕ} (q : Fin n → ℕ) (N : ℕ) (k : Fin (n - 1)) : ℤ :=
  if 0 < deltaInt q k then 2 * (N : ℤ) * deltaInt q k else 0

private def alphaTerm {n : ℕ} (q : Fin n → ℕ) (N : ℕ) (k : Fin (n - 1)) : ℤ :=
  if deltaInt q k < 0 then -2 * (N : ℤ) * deltaInt q k else 0

private lemma flipSum_dvd_of_dvd_L {n : ℕ} (q : Fin n → ℕ) (N : ℕ)
    (hHL : (actualLatticeStep q N : ℤ) ∣ (profileSum q : ℤ))
    {x y : Fin n → ℕ} (hx : Finset.univ.sum x = N) (hy : Finset.univ.sum y = N) :
    (actualLatticeStep q N : ℤ) ∣
      ((Finset.univ : Finset (Fin (n - 1))).sum (edgeFlipTerm q N x) -
        (Finset.univ : Finset (Fin (n - 1))).sum (edgeFlipTerm q N y)) := by
  have h1 := dvd_trans hHL (scaledDTV_mod_profileSum q N x)
  have h2 := dvd_trans hHL (scaledDTV_mod_profileSum q N y)
  have h3 := actualLatticeStep_dvd_sub q N hy hx
  have := dvd_sub h3 (dvd_sub h1 h2)
  exact dvd_eq (this) (by ring)

private lemma flipSum_spikeVec {n : ℕ} (hn : 3 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ i : Fin n, 0 < q i) {N : ℕ} (hN : 1 ≤ N) (j : Fin n) :
    (Finset.univ : Finset (Fin (n - 1))).sum (edgeFlipTerm q N (spikeVec j N)) =
      (if hj0 : 0 < j.1 then betaTerm q N ⟨j.1 - 1, by omega⟩ else 0) +
        (if hj1 : j.1 < n - 1 then alphaTerm q N ⟨j.1, hj1⟩ else 0) := by
  have hterm : ∀ k : Fin (n - 1), edgeFlipTerm q N (spikeVec j N) k =
      (if k.1 + 1 = j.1 then betaTerm q N k else 0) +
        (if k.1 = j.1 then alphaTerm q N k else 0) := by
    intro k
    have hdlt := deltaInt_abs_lt hn hq k
    rw [abs_lt] at hdlt
    have hNz : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    by_cases h1 : k.1 + 1 = j.1
    · have h2 : k.1 ≠ j.1 := by omega
      have he : edgeInt q N (spikeVec j N) k =
          (N : ℤ) * (profileSum q : ℤ) - (N : ℤ) * deltaInt q k := by
        simp [edgeInt_eq, spikeVec, Fin.ext_iff, h1, h2]; ring
      have hpos : 0 < edgeInt q N (spikeVec j N) k := by rw [he]; nlinarith
      simp [edgeFlipTerm, betaTerm, h1, h2, hpos, not_lt_of_gt hpos]
    · by_cases h2 : k.1 = j.1
      · have he : edgeInt q N (spikeVec j N) k =
            -(N : ℤ) * (profileSum q : ℤ) - (N : ℤ) * deltaInt q k := by
          simp [edgeInt_eq, spikeVec, Fin.ext_iff, h2]; ring
        have hneg : edgeInt q N (spikeVec j N) k < 0 := by rw [he]; nlinarith
        simp [edgeFlipTerm, alphaTerm, h2, hneg, not_lt_of_gt hneg]
      · have he : edgeInt q N (spikeVec j N) k = -(N : ℤ) * deltaInt q k := by
          simp [edgeInt_eq, spikeVec, Fin.ext_iff, h1, h2]
        simp only [edgeFlipTerm, he, h1, h2, ↓reduceIte, add_zero]
        split_ifs with g1 g2
        · exfalso; nlinarith [g1.1, g1.2]
        · exfalso; nlinarith [g2.1, g2.2]
        · rfl
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · split_ifs with hj0
    · rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
      · simp [Nat.sub_add_cancel hj0]
      · intro k _ hkne
        exact if_neg (fun heq => hkne (Fin.ext (by dsimp; omega)))
      · intro h; exact (h (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun k _ => if_neg (by omega)
  · split_ifs with hj1
    · rw [Finset.sum_eq_single ⟨j.1, hj1⟩]
      · simp
      · intro k _ hkne
        exact if_neg (fun heq => hkne (Fin.ext heq))
      · intro h; exact (h (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun k _ => if_neg (by have := k.2; omega)

private lemma vertex_weight_dvd {n : ℕ} (hn : 3 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ i : Fin n, 0 < q i) {N : ℕ} (hN : 1 ≤ N)
    (hHL : (actualLatticeStep q N : ℤ) ∣ (profileSum q : ℤ)) :
    (∃ jmin : Fin n,
      (Finset.univ : Finset (Fin (n - 1))).sum (edgeFlipTerm q N (spikeVec jmin N)) = 0) ∧
    ∀ j : Fin n, (actualLatticeStep q N : ℤ) ∣
      ((if hj0 : 0 < j.1 then betaTerm q N ⟨j.1 - 1, by omega⟩ else 0) +
        (if hj1 : j.1 < n - 1 then alphaTerm q N ⟨j.1, hj1⟩ else 0)) := by
  obtain ⟨jmin, _, hjmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin n)) q ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have h0 : (Finset.univ : Finset (Fin (n - 1))).sum (edgeFlipTerm q N (spikeVec jmin N)) = 0 := by
    rw [flipSum_spikeVec hn hq hN jmin]
    have hb : (if hj0 : 0 < jmin.1 then betaTerm q N ⟨jmin.1 - 1, by omega⟩ else 0) = 0 := by
      split_ifs with hj0
      · dsimp only [betaTerm, deltaInt]
        have hle := hjmin ⟨jmin.1 - 1, by omega⟩ (Finset.mem_univ _)
        have hsub : (⟨jmin.1 - 1 + 1, by omega⟩ : Fin n) = jmin := by ext; dsimp; omega
        refine if_neg ?_
        rw [hsub]
        omega
      · rfl
    have ha : (if hj1 : jmin.1 < n - 1 then alphaTerm q N ⟨jmin.1, hj1⟩ else 0) = 0 := by
      split_ifs with hj1
      · dsimp only [alphaTerm, deltaInt]
        have hle := hjmin ⟨jmin.1 + 1, by omega⟩ (Finset.mem_univ _)
        have hself : (⟨jmin.1, by omega⟩ : Fin n) = jmin := Fin.ext rfl
        refine if_neg ?_
        rw [hself]
        omega
      · rfl
    rw [hb, ha, add_zero]
  refine ⟨⟨jmin, h0⟩, fun j => ?_⟩
  have hd := flipSum_dvd_of_dvd_L q N hHL (sum_spikeVec j N) (sum_spikeVec jmin N)
  rwa [h0, sub_zero, flipSum_spikeVec hn hq hN j] at hd

private lemma non_peak_edge_dvd {n : ℕ} (hn : 3 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ i : Fin n, 0 < q i) {N : ℕ} (hN : 1 ≤ N)
    (hHL : (actualLatticeStep q N : ℤ) ∣ (profileSum q : ℤ)) :
    (∀ k : Fin (n - 1), deltaInt q k < 0 →
      (k.1 = 0 ∨ q ⟨k.1, by omega⟩ ≤ q ⟨k.1 - 1, by omega⟩) →
      (actualLatticeStep q N : ℤ) ∣ alphaTerm q N k) ∧
    (∀ k : Fin (n - 1), 0 < deltaInt q k →
      (k.1 + 1 = n - 1 ∨ q ⟨k.1 + 1, by omega⟩ ≤ q ⟨(k.1 + 2) % n, Nat.mod_lt _ (by omega)⟩) →
      (actualLatticeStep q N : ℤ) ∣ betaTerm q N k) := by
  have hw := (vertex_weight_dvd hn hq hN hHL).2
  refine ⟨?_, ?_⟩
  · intro k _ hor
    have hk := hw ⟨k.1, by omega⟩
    simp only [k.2, ↓reduceDIte] at hk
    rcases hor with hk0 | hle
    · have hk0f : (⟨k.1, k.2⟩ : Fin (n - 1)) = k := Fin.ext rfl
      rw [hk0f] at hk
      simpa [hk0] using hk
    · rcases eq_or_ne k.1 0 with hk0 | hkne
      · have hk0f : (⟨k.1, k.2⟩ : Fin (n - 1)) = k := Fin.ext rfl
        rw [hk0f] at hk; simpa [hk0] using hk
      · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero hkne
        simp only [hkpos, ↓reduceDIte] at hk
        have hb0 : betaTerm q N ⟨k.1 - 1, by omega⟩ = 0 := by
          unfold betaTerm deltaInt
          refine if_neg ?_
          have hsub : (⟨(⟨k.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ : Fin n) =
              ⟨k.1, by omega⟩ := by ext; dsimp; omega
          rw [hsub]; dsimp; omega
        have hkf : (⟨k.1, k.2⟩ : Fin (n - 1)) = k := Fin.ext rfl
        rw [hb0, zero_add, hkf] at hk
        exact hk
  · intro k _ hor
    have hk := hw ⟨k.1 + 1, by omega⟩
    have hpos : 0 < k.1 + 1 := by omega
    simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel] at hk
    rcases hor with hlast | hle
    · have hnot : ¬ k.1 + 1 < n - 1 := by omega
      simp only [hnot, ↓reduceDIte, add_zero] at hk
      exact hk
    · by_cases hlt : k.1 + 1 < n - 1
      · simp only [hlt, ↓reduceDIte] at hk
        have hmod : (⟨(k.1 + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
            ⟨k.1 + 2, by omega⟩ := by ext; exact Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hle
        have ha0 : alphaTerm q N ⟨k.1 + 1, hlt⟩ = 0 := by
          have hneg : ¬ (deltaInt q ⟨k.1 + 1, hlt⟩ < 0) := by
            unfold deltaInt; dsimp
            have : (q ⟨k.1 + 1, by omega⟩ : ℤ) ≤ (q ⟨k.1 + 2, by omega⟩ : ℤ) :=
              Int.ofNat_le.mpr hle
            linarith
          unfold alphaTerm; exact if_neg hneg
        rwa [ha0, add_zero] at hk
      · simp only [hlt, ↓reduceDIte, add_zero] at hk
        exact hk

private lemma flipSum_adj_pair {n : ℕ} {q : Fin n → ℕ} {N : ℕ}
    (j : ℕ) (hj : j + 1 < n) (a b : ℕ) :
    (Finset.univ : Finset (Fin (n - 1))).sum
        (edgeFlipTerm q N (pairVec ⟨j, by omega⟩ ⟨j + 1, hj⟩ a b)) =
      (if hj0 : 0 < j then
        edgeFlipTerm q N (pairVec ⟨j, by omega⟩ ⟨j + 1, hj⟩ a b) ⟨j - 1, by omega⟩ else 0) +
      edgeFlipTerm q N (pairVec ⟨j, by omega⟩ ⟨j + 1, hj⟩ a b) ⟨j, by omega⟩ +
      (if hj1 : j + 1 < n - 1 then
        edgeFlipTerm q N (pairVec ⟨j, by omega⟩ ⟨j + 1, hj⟩ a b) ⟨j + 1, hj1⟩ else 0) := by
  set x := pairVec (⟨j, by omega⟩ : Fin n) ⟨j + 1, hj⟩ a b
  have hzero : ∀ k : Fin (n - 1), k.1 + 1 ≠ j → k.1 ≠ j → k.1 ≠ j + 1 →
      edgeFlipTerm q N x k = 0 := by
    intro k h1 h2 h3
    have h4 : k.1 + 1 ≠ j + 1 := by omega
    have he : edgeInt q N x k = -(N : ℤ) * deltaInt q k := by
      simp [edgeInt_eq, x, pairVec, Fin.ext_iff, h1, h2, h3]
    simp only [edgeFlipTerm, he]
    split_ifs with g1 g2
    · exfalso; nlinarith [g1.1, g1.2]
    · exfalso; nlinarith [g2.1, g2.2]
    · rfl
  have hsplit : ∀ k : Fin (n - 1), edgeFlipTerm q N x k =
      (if k.1 + 1 = j then edgeFlipTerm q N x k else 0) +
      (if k.1 = j then edgeFlipTerm q N x k else 0) +
      (if k.1 = j + 1 then edgeFlipTerm q N x k else 0) := by
    intro k
    by_cases h1 : k.1 + 1 = j
    · have h2 : k.1 ≠ j := by omega
      have h3 : k.1 ≠ j + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : k.1 = j
      · have h3 : k.1 ≠ j + 1 := by omega
        simp [h2]
      · by_cases h3 : k.1 = j + 1
        · have h1' : j + 1 + 1 ≠ j := by omega
          simp [h3, h1']
        · simp [h1, h2, h3, hzero k h1 h2 h3]
  conv_lhs => arg 2; ext k; rw [hsplit k]
  simp only [Finset.sum_add_distrib]
  congr 1
  · congr 1
    · split_ifs with hj0
      · rw [Finset.sum_eq_single ⟨j - 1, by omega⟩]
        · simp [Nat.sub_add_cancel hj0]
        · intro k _ hne; exact if_neg (fun h => hne (Fin.ext (by dsimp; omega)))
        · intro h; exact (h (Finset.mem_univ _)).elim
      · exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
    · rw [Finset.sum_eq_single ⟨j, by omega⟩]
      · simp
      · intro k _ hne; exact if_neg (fun h => hne (Fin.ext h))
      · intro h; exact (h (Finset.mem_univ _)).elim
  · split_ifs with hj1
    · rw [Finset.sum_eq_single ⟨j + 1, hj1⟩]
      · simp
      · intro k _ hne; exact if_neg (fun h => hne (Fin.ext h))
      · intro h; exact (h (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun k _ => if_neg (by have := k.2; omega)

private lemma peak_separate_left {n : ℕ} (hn : 4 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ i : Fin n, 0 < q i) {N : ℕ} (hN : 3 ≤ N)
    (hHL : (actualLatticeStep q N : ℤ) ∣ (profileSum q : ℤ))
    (j : Fin n) (hj0 : 0 < j.1) (hj1 : j.1 + 1 < n)
    (hleft : q ⟨j.1 - 1, by omega⟩ < q j) (hright : q ⟨j.1 + 1, hj1⟩ < q j)
    (hdom : N * q j ≤ (N - 1) * profileSum q + N * q ⟨j.1 - 1, by omega⟩) :
    (actualLatticeStep q N : ℤ) ∣ 2 * (N : ℤ) * deltaInt q ⟨j.1 - 1, by omega⟩ ∧
      (actualLatticeStep q N : ℤ) ∣ 2 * (N : ℤ) * deltaInt q ⟨j.1, by omega⟩ := by
  set L := profileSum q
  set H := actualLatticeStep q N
  obtain ⟨⟨jmin, hjmin0⟩, hw⟩ := vertex_weight_dvd (by omega) hq (by omega) hHL
  have hnp := non_peak_edge_dvd (by omega) hq (by omega) hHL
  have hdl_pos : 0 < deltaInt q ⟨j.1 - 1, by omega⟩ := by
    unfold deltaInt
    have hsub : (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j := by ext; dsimp; omega
    dsimp; rw [hsub]; omega
  have hdr_neg : deltaInt q ⟨j.1, by omega⟩ < 0 := by
    dsimp [deltaInt]; omega
  have hwj : (H : ℤ) ∣
      (betaTerm q N ⟨j.1 - 1, by omega⟩ + alphaTerm q N ⟨j.1, by omega⟩) := by
    have := hw j
    have hjlt : j.1 < n - 1 := by omega
    simpa only [hj0, hjlt, ↓reduceDIte] using this
  have hflip_dvd : ∀ x : Fin n → ℕ, Finset.univ.sum x = N →
      (H : ℤ) ∣ (Finset.univ : Finset (Fin (n - 1))).sum (edgeFlipTerm q N x) := by
    intro x hx
    have := flipSum_dvd_of_dvd_L q N hHL hx (sum_spikeVec jmin N)
    rwa [hjmin0, sub_zero] at this
  have hright_tail : ∀ b : ℕ, 1 ≤ b → ∀ hlt : j.1 + 1 < n - 1,
      (H : ℤ) ∣ edgeFlipTerm q N (pairVec j ⟨j.1 + 1, hj1⟩ (N - b) b) ⟨j.1 + 1, hlt⟩ := by
    intro b _ hlt
    dsimp only [edgeFlipTerm]
    split_ifs with g1 g2
    · exfalso
      have he : edgeInt q N (pairVec j ⟨j.1 + 1, hj1⟩ (N - b) b) ⟨j.1 + 1, hlt⟩ =
          -(b : ℤ) * (L : ℤ) - (N : ℤ) * deltaInt q ⟨j.1 + 1, hlt⟩ := by
        have h1 : j.1 + 1 + 1 ≠ j.1 := by omega
        have h2 : j.1 + 1 + 1 ≠ j.1 + 1 := by omega
        have h3 : j.1 + 1 ≠ j.1 := by omega
        simp [edgeInt_eq, pairVec, Fin.ext_iff, h1, L]; ring
      have hLpos : 0 < (L : ℤ) := Nat.cast_pos.mpr (profileSum_pos (by omega) hq)
      have hbpos : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast ‹1 ≤ b›
      nlinarith [g1.1, g1.2]
    · have hadvd := hnp.1 ⟨j.1 + 1, hlt⟩ g2.1 (Or.inr (by
        simp only [add_tsub_cancel_right, Fin.eta]; exact le_of_lt hright))
      simpa only [alphaTerm, if_pos g2.1] using hadvd
    · exact dvd_zero _
  have hleft_tail : ∀ k : ℕ, 1 ≤ k → ∀ hgt : 0 < j.1 - 1,
      (H : ℤ) ∣
        edgeFlipTerm q N (pairVec ⟨j.1 - 1, by omega⟩ j k (N - k)) ⟨j.1 - 1 - 1, by omega⟩ := by
    intro k _ hgt
    dsimp only [edgeFlipTerm]
    split_ifs with g1 g2
    · have hbdvd := hnp.2 ⟨j.1 - 1 - 1, by omega⟩ g1.1 (Or.inr (by
        have h1 : (⟨j.1 - 1 - 1 + 1, by omega⟩ : Fin n) = ⟨j.1 - 1, by omega⟩ := by
          ext; dsimp; omega
        have h2 : (⟨(j.1 - 1 - 1 + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j := by
          ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
        dsimp; rw [h1, h2]; exact le_of_lt hleft))
      simpa only [betaTerm, if_pos g1.1] using hbdvd
    · exfalso
      have he : edgeInt q N (pairVec ⟨j.1 - 1, by omega⟩ j k (N - k)) ⟨j.1 - 1 - 1, by omega⟩ =
          (k : ℤ) * (L : ℤ) - (N : ℤ) * deltaInt q ⟨j.1 - 1 - 1, by omega⟩ := by
        have h1 : j.1 - 1 - 1 + 1 = j.1 - 1 := by omega
        have h3 : j.1 - 1 - 1 ≠ j.1 - 1 := by omega
        have h4 : j.1 - 1 - 1 ≠ j.1 := by omega
        have h5 : j.1 - 1 ≠ j.1 := by omega
        simp [edgeInt_eq, pairVec, Fin.ext_iff, h1, h3, h4, h5, L]; ring
      have hLpos : 0 < (L : ℤ) := Nat.cast_pos.mpr (profileSum_pos (by omega) hq)
      have hkpos : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast ‹1 ≤ k›
      nlinarith [g2.1, g2.2]
    · exact dvd_zero _
  have hbeta_or_alpha :
      (H : ℤ) ∣ betaTerm q N ⟨j.1 - 1, by omega⟩ ∨
        (H : ℤ) ∣ alphaTerm q N ⟨j.1, by omega⟩ := by
    by_cases hhi : (N - 2) * L + N * q ⟨j.1 + 1, hj1⟩ < N * q j
    · left
      set x := pairVec j ⟨j.1 + 1, hj1⟩ (N - 1) 1
      have hfx := hflip_dvd x ((sum_pairVec _ _ _ _).trans (by omega))
      rw [flipSum_adj_pair j.1 hj1 (N - 1) 1, dif_pos hj0] at hfx
      have hmid : edgeFlipTerm q N x ⟨j.1, by omega⟩ = 0 := by
        have he : edgeInt q N x ⟨j.1, by omega⟩ =
            -((N : ℤ) - 2) * (L : ℤ) - (N : ℤ) * deltaInt q ⟨j.1, by omega⟩ := by
          have h1 : j.1 + 1 ≠ j.1 := by omega
          have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
          simp [edgeInt_eq, x, pairVec, Fin.ext_iff, hN1, L]; ring
        have hpos : 0 < edgeInt q N x ⟨j.1, by omega⟩ := by
          rw [he]; dsimp [deltaInt]
          zify [show 2 ≤ N by omega] at hhi
          linarith
        simp [edgeFlipTerm, not_lt_of_gt hdr_neg, not_lt_of_gt hpos]
      have htail : (H : ℤ) ∣
          (if hlt : j.1 + 1 < n - 1 then edgeFlipTerm q N x ⟨j.1 + 1, hlt⟩ else 0) := by
        split_ifs with hlt
        · exact hright_tail 1 le_rfl hlt
        · exact dvd_zero _
      have hl_val : (H : ℤ) ∣
          (edgeFlipTerm q N x ⟨j.1 - 1, by omega⟩ - betaTerm q N ⟨j.1 - 1, by omega⟩) := by
        have he : edgeInt q N x ⟨j.1 - 1, by omega⟩ =
            ((N : ℤ) - 1) * (L : ℤ) - (N : ℤ) * deltaInt q ⟨j.1 - 1, by omega⟩ := by
          have h1 : j.1 - 1 + 1 = j.1 := by omega
          have h3 : j.1 - 1 ≠ j.1 := by omega
          have h4 : j.1 - 1 ≠ j.1 + 1 := by omega
          have h5 : j.1 ≠ j.1 + 1 := by omega
          have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
          simp [edgeInt_eq, x, pairVec, Fin.ext_iff, h1, h3, h4, hN1, L]; ring
        have hnn : 0 ≤ edgeInt q N x ⟨j.1 - 1, by omega⟩ := by
          rw [he]; unfold deltaInt; dsimp
          have h1 : (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j := by ext; dsimp; omega
          rw [h1]; zify [show 1 ≤ N by omega] at hdom; linarith
        rcases lt_or_eq_of_le hnn with hpos | heq0
        · simp [edgeFlipTerm, betaTerm, hdl_pos, hpos]
        · have hzero : edgeFlipTerm q N x ⟨j.1 - 1, by omega⟩ = 0 := by
            simp [edgeFlipTerm, ← heq0]
          rw [hzero, zero_sub, betaTerm, if_pos hdl_pos]
          have hNd : (N : ℤ) * deltaInt q ⟨j.1 - 1, by omega⟩ = ((N : ℤ) - 1) * (L : ℤ) := by
            linarith
          have hrew : -(2 * (N : ℤ) * deltaInt q ⟨j.1 - 1, by omega⟩) =
              (L : ℤ) * (-2 * ((N : ℤ) - 1)) := by
            calc -(2 * (N : ℤ) * deltaInt q ⟨j.1 - 1, by omega⟩)
                = -2 * ((N : ℤ) * deltaInt q ⟨j.1 - 1, by omega⟩) := by ring
              _ = (L : ℤ) * (-2 * ((N : ℤ) - 1)) := by rw [hNd]; ring
          rw [hrew]; exact dvd_mul_of_dvd_left hHL _
      rw [hmid, add_zero] at hfx
      have h1 : (H : ℤ) ∣ edgeFlipTerm q N x ⟨j.1 - 1, by omega⟩ :=
        dvd_eq (dvd_sub hfx htail) (by ring)
      exact dvd_eq (dvd_sub h1 hl_val) (by ring)
    · set u := N * (q j - q ⟨j.1 + 1, hj1⟩)
      set v := N * (q j - q ⟨j.1 - 1, by omega⟩)
      have hule : u ≤ (N - 2) * L := by
        have := Nat.le_of_not_lt hhi
        have := Nat.mul_sub_left_distrib N (q j) (q ⟨j.1 + 1, hj1⟩)
        omega
      have hvle : v ≤ (N - 1) * L := by
        have := Nat.mul_sub_left_distrib N (q j) (q ⟨j.1 - 1, by omega⟩)
        omega
      have hLpos : 0 < L := profileSum_pos (by omega) hq
      have hupos : 0 < u := Nat.mul_pos (by omega) (by omega)
      have hvpos : 0 < v := Nat.mul_pos (by omega) (by omega)
      rcases le_or_gt u v with huv | hvu
      · right
        set k := (N * L - u) / L
        have hk2 : 2 ≤ k := by
          refine (Nat.le_div_iff_mul_le hLpos).mpr ?_
          have : 2 * L + (N - 2) * L = N * L := by rw [← Nat.add_mul]; congr 1; omega
          omega
        have hklt : k ≤ N - 1 := by
          have h1 : k * L ≤ N * L - u := Nat.div_mul_le_self _ L
          have hNL : 0 < N * L := Nat.mul_pos (by omega) hLpos
          have h2 : k * L < N * L := by omega
          have h3 : k < N := (Nat.mul_lt_mul_right hLpos).mp h2
          omega
        have huNL : u ≤ N * L :=
          le_trans hule (Nat.mul_le_mul_right L (by omega))
        have hkmul : k * L + u ≤ N * L := by
          have h : k * L ≤ N * L - u := Nat.div_mul_le_self (N * L - u) L; omega
        have hk2low : N * L ≤ 2 * k * L + v := by
          have hgt : N * L - u < (k + 1) * L := by
            have h := Nat.lt_div_mul_add (a := N * L - u) hLpos
            rwa [show k * L + L = (k + 1) * L by ring] at h
          by_cases hk3 : 3 ≤ k
          · have : (k + 1) * L ≤ 2 * k * L := Nat.mul_le_mul_right L (by omega)
            omega
          · have hkeq : k = 2 := by omega
            rw [hkeq] at hgt ⊢
            have : 3 * L + (N - 3) * L = N * L := by rw [← Nat.add_mul]; congr 1; omega
            omega
        set x := pairVec ⟨j.1 - 1, by omega⟩ j k (N - k)
        have hfx := hflip_dvd x ((sum_pairVec _ _ _ _).trans (by omega))
        have hsub : j.1 - 1 + 1 = j.1 := by omega
        have hfx' := flipSum_adj_pair (q := q) (N := N) (j.1 - 1) (by omega) k (N - k)
        have hfj : (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j := by ext; dsimp; omega
        simp only [hfj] at hfx'
        rw [hfx'] at hfx
        have hlt_j : j.1 < n - 1 := by omega
        have hlt_j' : j.1 - 1 + 1 < n - 1 := by omega
        simp only [hlt_j', ↓reduceDIte] at hfx
        have htail : (H : ℤ) ∣
            (if hgt : 0 < j.1 - 1 then edgeFlipTerm q N x ⟨j.1 - 1 - 1, by omega⟩ else 0) := by
          split_ifs with hgt
          · exact hleft_tail k (by omega) hgt
          · exact dvd_zero _
        have hmid : edgeFlipTerm q N x ⟨j.1 - 1, by omega⟩ = 0 := by
          have he : edgeInt q N x ⟨j.1 - 1, by omega⟩ =
              ((N : ℤ) - 2 * (k : ℤ)) * (L : ℤ) - (N : ℤ) * deltaInt q ⟨j.1 - 1, by omega⟩ := by
            have h1 : j.1 - 1 ≠ j.1 := by omega
            have hNk : ((N - k : ℕ) : ℤ) = (N : ℤ) - (k : ℤ) := by omega
            simp [edgeInt_eq, x, pairVec, Fin.ext_iff, hsub, h1, h1.symm, hNk, L]; ring
          have hle0 : edgeInt q N x ⟨j.1 - 1, by omega⟩ ≤ 0 := by
            rw [he]
            have hvz : (N : ℤ) * deltaInt q ⟨j.1 - 1, by omega⟩ = (v : ℤ) := by
              unfold deltaInt; dsimp [v]
              have hfj : (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j := by ext; dsimp; omega
              rw [hfj]; zify [le_of_lt hleft]
            have hkz : (N : ℤ) * (L : ℤ) ≤ 2 * (k : ℤ) * (L : ℤ) + (v : ℤ) := by
              exact_mod_cast hk2low
            linarith
          simp [edgeFlipTerm, not_lt_of_ge hle0, not_lt_of_gt hdl_pos]
        have hr_val : (H : ℤ) ∣
            (edgeFlipTerm q N x ⟨j.1, hlt_j⟩ - alphaTerm q N ⟨j.1, hlt_j⟩) := by
          have he : edgeInt q N x ⟨j.1, hlt_j⟩ =
              -((N : ℤ) - (k : ℤ)) * (L : ℤ) - (N : ℤ) * deltaInt q ⟨j.1, hlt_j⟩ := by
            have h1 : j.1 + 1 ≠ j.1 - 1 := by omega
            have h3 : j.1 ≠ j.1 - 1 := by omega
            have hNk : ((N - k : ℕ) : ℤ) = (N : ℤ) - (k : ℤ) := by omega
            simp [edgeInt_eq, x, pairVec, Fin.ext_iff, h1, h3, hNk]; ring
          have hle0 : edgeInt q N x ⟨j.1, hlt_j⟩ ≤ 0 := by
            rw [he]
            have huz : -(N : ℤ) * deltaInt q ⟨j.1, hlt_j⟩ = (u : ℤ) := by
              dsimp [u, deltaInt]; zify [le_of_lt hright]; ring
            have hkz : (k : ℤ) * (L : ℤ) + (u : ℤ) ≤ (N : ℤ) * (L : ℤ) := by
              exact_mod_cast hkmul
            linarith
          rcases lt_or_eq_of_le hle0 with hneg | heq0
          · simp [edgeFlipTerm, alphaTerm, hdr_neg, hneg, not_lt_of_gt hdr_neg]
          · have hzero : edgeFlipTerm q N x ⟨j.1, hlt_j⟩ = 0 := by
              simp [edgeFlipTerm, ← heq0]
            rw [hzero, zero_sub, alphaTerm, if_pos hdr_neg]
            have hNd : (N : ℤ) * deltaInt q ⟨j.1, hlt_j⟩ = -((N : ℤ) - (k : ℤ)) * (L : ℤ) := by
              linarith
            have hrew : -(-2 * (N : ℤ) * deltaInt q ⟨j.1, hlt_j⟩) =
                (L : ℤ) * (-2 * ((N : ℤ) - (k : ℤ))) := by
              calc -(-2 * (N : ℤ) * deltaInt q ⟨j.1, hlt_j⟩)
                  = 2 * ((N : ℤ) * deltaInt q ⟨j.1, hlt_j⟩) := by ring
                _ = (L : ℤ) * (-2 * ((N : ℤ) - (k : ℤ))) := by rw [hNd]; ring
            rw [hrew]; exact dvd_mul_of_dvd_left hHL _
        rw [hmid, add_zero] at hfx
        have hefj : (⟨j.1 - 1 + 1, hlt_j'⟩ : Fin (n - 1)) = ⟨j.1, hlt_j⟩ := by
          ext; dsimp; omega
        rw [hefj] at hfx
        have h1 : (H : ℤ) ∣ edgeFlipTerm q N x ⟨j.1, hlt_j⟩ :=
          dvd_eq (dvd_sub hfx htail) (by ring)
        exact dvd_eq (dvd_sub h1 hr_val) (by ring)
      · left
        have hvle2 : v ≤ (N - 2) * L := le_trans (le_of_lt hvu) hule
        set k := (N * L - v) / L
        have hk2 : 2 ≤ k := by
          refine (Nat.le_div_iff_mul_le hLpos).mpr ?_
          have : 2 * L + (N - 2) * L = N * L := by rw [← Nat.add_mul]; congr 1; omega
          omega
        have hklt : k ≤ N - 1 := by
          have h1 : k * L ≤ N * L - v := Nat.div_mul_le_self _ L
          have hNL : 0 < N * L := Nat.mul_pos (by omega) hLpos
          have h3 : k < N := (Nat.mul_lt_mul_right hLpos).mp (by omega)
          omega
        have hvNL : v ≤ N * L :=
          le_trans hvle (Nat.mul_le_mul_right L (by omega))
        have hkmul : k * L + v ≤ N * L := by
          have h : k * L ≤ N * L - v := Nat.div_mul_le_self (N * L - v) L; omega
        have hk2low : N * L ≤ 2 * k * L + u := by
          have hgt : N * L - v < (k + 1) * L := by
            have h := Nat.lt_div_mul_add (a := N * L - v) hLpos
            rwa [show k * L + L = (k + 1) * L by ring] at h
          by_cases hk3 : 3 ≤ k
          · have : (k + 1) * L ≤ 2 * k * L := Nat.mul_le_mul_right L (by omega)
            omega
          · have hkeq : k = 2 := by omega
            rw [hkeq] at hgt ⊢
            have : 3 * L + (N - 3) * L = N * L := by rw [← Nat.add_mul]; congr 1; omega
            omega
        set x := pairVec j ⟨j.1 + 1, hj1⟩ (N - k) k
        have hfx := hflip_dvd x ((sum_pairVec _ _ _ _).trans (by omega))
        rw [flipSum_adj_pair j.1 hj1 (N - k) k, dif_pos hj0] at hfx
        have htail : (H : ℤ) ∣
            (if hlt : j.1 + 1 < n - 1 then edgeFlipTerm q N x ⟨j.1 + 1, hlt⟩ else 0) := by
          split_ifs with hlt
          · exact hright_tail k (by omega) hlt
          · exact dvd_zero _
        have hmid : edgeFlipTerm q N x ⟨j.1, by omega⟩ = 0 := by
          have he : edgeInt q N x ⟨j.1, by omega⟩ =
              (2 * (k : ℤ) - (N : ℤ)) * (L : ℤ) - (N : ℤ) * deltaInt q ⟨j.1, by omega⟩ := by
            have h1 : j.1 + 1 ≠ j.1 := by omega
            have hNk : ((N - k : ℕ) : ℤ) = (N : ℤ) - (k : ℤ) := by omega
            simp [edgeInt_eq, x, pairVec, Fin.ext_iff, hNk, L]; ring
          have hge0 : 0 ≤ edgeInt q N x ⟨j.1, by omega⟩ := by
            rw [he]
            have huz : -(N : ℤ) * deltaInt q ⟨j.1, by omega⟩ = (u : ℤ) := by
              dsimp [u, deltaInt]; zify [le_of_lt hright]; ring
            have hkz : (N : ℤ) * (L : ℤ) ≤ 2 * (k : ℤ) * (L : ℤ) + (u : ℤ) := by
              exact_mod_cast hk2low
            linarith
          simp [edgeFlipTerm, not_lt_of_ge hge0, not_lt_of_gt hdr_neg]
        have hl_val : (H : ℤ) ∣
            (edgeFlipTerm q N x ⟨j.1 - 1, by omega⟩ - betaTerm q N ⟨j.1 - 1, by omega⟩) := by
          have hsub : j.1 - 1 + 1 = j.1 := by omega
          have he : edgeInt q N x ⟨j.1 - 1, by omega⟩ =
              ((N : ℤ) - (k : ℤ)) * (L : ℤ) - (N : ℤ) * deltaInt q ⟨j.1 - 1, by omega⟩ := by
            have h3 : j.1 - 1 ≠ j.1 := by omega
            have h4 : j.1 - 1 ≠ j.1 + 1 := by omega
            have h5 : j.1 ≠ j.1 + 1 := by omega
            have hNk : ((N - k : ℕ) : ℤ) = (N : ℤ) - (k : ℤ) := by omega
            simp [edgeInt_eq, x, pairVec, Fin.ext_iff, hsub, h3, h4, hNk, L]; ring
          have hge0 : 0 ≤ edgeInt q N x ⟨j.1 - 1, by omega⟩ := by
            rw [he]
            have hvz : (N : ℤ) * deltaInt q ⟨j.1 - 1, by omega⟩ = (v : ℤ) := by
              unfold deltaInt; dsimp [v]
              have hfj : (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j := by ext; dsimp; omega
              rw [hfj]; zify [le_of_lt hleft]
            have hkz : (k : ℤ) * (L : ℤ) + (v : ℤ) ≤ (N : ℤ) * (L : ℤ) := by
              exact_mod_cast hkmul
            linarith
          rcases lt_or_eq_of_le hge0 with hpos | heq0
          · simp [edgeFlipTerm, betaTerm, hdl_pos, hpos]
          · have hzero : edgeFlipTerm q N x ⟨j.1 - 1, by omega⟩ = 0 := by
              simp [edgeFlipTerm, ← heq0]
            rw [hzero, zero_sub, betaTerm, if_pos hdl_pos]
            have hNd : (N : ℤ) * deltaInt q ⟨j.1 - 1, by omega⟩ = ((N : ℤ) - (k : ℤ)) * (L : ℤ) :=
              by linarith
            have hrew : -(2 * (N : ℤ) * deltaInt q ⟨j.1 - 1, by omega⟩) =
                (L : ℤ) * (-2 * ((N : ℤ) - (k : ℤ))) := by
              calc -(2 * (N : ℤ) * deltaInt q ⟨j.1 - 1, by omega⟩)
                  = -2 * ((N : ℤ) * deltaInt q ⟨j.1 - 1, by omega⟩) := by ring
                _ = (L : ℤ) * (-2 * ((N : ℤ) - (k : ℤ))) := by rw [hNd]; ring
            rw [hrew]; exact dvd_mul_of_dvd_left hHL _
        rw [hmid, add_zero] at hfx
        have h1 : (H : ℤ) ∣ edgeFlipTerm q N x ⟨j.1 - 1, by omega⟩ :=
          dvd_eq (dvd_sub hfx htail) (by ring)
        exact dvd_eq (dvd_sub h1 hl_val) (by ring)
  rcases hbeta_or_alpha with hb | ha
  · have ha : (H : ℤ) ∣ alphaTerm q N ⟨j.1, by omega⟩ := by
      simpa using dvd_sub hwj hb
    rw [betaTerm, if_pos hdl_pos] at hb
    rw [alphaTerm, if_pos hdr_neg] at ha
    exact ⟨hb, by simpa using ha.neg_right⟩
  · have hb : (H : ℤ) ∣ betaTerm q N ⟨j.1 - 1, by omega⟩ := by
      simpa using dvd_sub hwj ha
    rw [betaTerm, if_pos hdl_pos] at hb
    rw [alphaTerm, if_pos hdr_neg] at ha
    exact ⟨hb, by simpa using ha.neg_right⟩

private lemma edge_dvd_unless_spike {n : ℕ} (hn : 4 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ i : Fin n, 0 < q i) {N : ℕ} (hN : 3 ≤ N) (k : Fin (n - 1))
    (hnot : ∀ j : Fin n, IsInteriorSpike q N j → k.1 + 1 ≠ j.1 ∧ k.1 ≠ j.1) :
    (actualLatticeStep q N : ℤ) ∣ 2 * (N : ℤ) * deltaInt q k := by
  have hHL := actualLatticeStep_dvd_profileSum hn hq hN
  have hnp := non_peak_edge_dvd (by omega) hq (by omega) hHL
  rcases lt_trichotomy (deltaInt q k) 0 with hneg | hzero | hpos
  · by_cases hpeak : 0 < k.1 ∧ q ⟨k.1 - 1, by omega⟩ < q ⟨k.1, by omega⟩
    · rcases hpeak with ⟨hk0, hleft⟩
      have hright : q ⟨k.1 + 1, by omega⟩ < q ⟨k.1, by omega⟩ := by
        dsimp [deltaInt] at hneg; omega
      have hnsp : ¬ IsInteriorSpike q N ⟨k.1, by omega⟩ := fun hs =>
        (hnot ⟨k.1, by omega⟩ hs).2 rfl
      have hnor : N * q ⟨k.1, by omega⟩ ≤ (N - 1) * profileSum q + N * q ⟨k.1 - 1, by omega⟩ ∨
          N * q ⟨k.1, by omega⟩ ≤ (N - 1) * profileSum q + N * q ⟨k.1 + 1, by omega⟩ := by
        by_contra h
        push Not at h
        exact hnsp ⟨hk0, by dsimp; omega, h.1, h.2⟩
      rcases hnor with hdom | hdom
      · exact (peak_separate_left hn hq hN hHL ⟨k.1, by omega⟩ hk0 (by dsimp; omega)
          hleft hright hdom).2
      · set jr : Fin n := ⟨n - 1 - k.1, by omega⟩
        have hsub1 : (⟨jr.1 - 1, by omega⟩ : Fin n).rev = ⟨k.1 + 1, by omega⟩ := by
          ext; dsimp [Fin.rev, jr]; omega
        have hsub0 : jr.rev = ⟨k.1, by omega⟩ := by
          ext; dsimp [Fin.rev, jr]; omega
        have hsub2 : (⟨jr.1 + 1, by dsimp [jr]; omega⟩ : Fin n).rev = ⟨k.1 - 1, by omega⟩ := by
          have hklt : k.1 < n - 1 := k.2
          ext; dsimp [Fin.rev, jr]; omega
        have hHLr : (actualLatticeStep (revVec q) N : ℤ) ∣ (profileSum (revVec q) : ℤ) := by
          rwa [actualLatticeStep_revVec, profileSum_revVec]
        have hqr : ∀ i : Fin n, 0 < revVec q i := fun i => hq i.rev
        have hsep := peak_separate_left hn hqr hN hHLr jr (by dsimp [jr]; omega)
          (by dsimp [jr]; omega)
          (by unfold revVec; rw [hsub1, hsub0]; exact hright)
          (by unfold revVec; rw [hsub2, hsub0]; exact hleft)
          (by rw [profileSum_revVec]; unfold revVec; rw [hsub1, hsub0]; exact hdom)
        have h1 := hsep.1
        rw [actualLatticeStep_revVec] at h1
        have hdeq : deltaInt (revVec q) ⟨jr.1 - 1, by omega⟩ = -deltaInt q k := by
          dsimp [deltaInt, revVec]
          have hadd : (⟨jr.1 - 1 + 1, by omega⟩ : Fin n) = jr := by ext; dsimp [jr]; omega
          rw [hadd, hsub0, hsub1]
          ring
        rwa [hdeq, mul_neg, dvd_neg] at h1
    · have ha := hnp.1 k hneg (by
        by_cases hk0 : k.1 = 0
        · exact Or.inl hk0
        · have hkp : 0 < k.1 := Nat.pos_of_ne_zero hk0
          exact Or.inr (Nat.le_of_not_lt fun hlt => hpeak ⟨hkp, hlt⟩))
      rw [alphaTerm, if_pos hneg] at ha
      simpa using ha.neg_right
  · simp [hzero]
  · by_cases hpeak : ∃ hk1 : k.1 + 1 < n - 1, q ⟨k.1 + 2, by omega⟩ < q ⟨k.1 + 1, by omega⟩
    · rcases hpeak with ⟨hk1, hright⟩
      have hleft : q ⟨k.1, by omega⟩ < q ⟨k.1 + 1, by omega⟩ := by
        dsimp [deltaInt] at hpos; omega
      have hnsp : ¬ IsInteriorSpike q N ⟨k.1 + 1, by omega⟩ := fun hs =>
        (hnot ⟨k.1 + 1, by omega⟩ hs).1 rfl
      have hnor : N * q ⟨k.1 + 1, by omega⟩ ≤ (N - 1) * profileSum q + N * q ⟨k.1, by omega⟩ ∨
          N * q ⟨k.1 + 1, by omega⟩ ≤ (N - 1) * profileSum q + N * q ⟨k.1 + 2, by omega⟩ := by
        by_contra h
        push Not at h
        exact hnsp ⟨by dsimp; omega, by dsimp; omega, h.1, h.2⟩
      rcases hnor with hdom | hdom
      · exact (peak_separate_left hn hq hN hHL ⟨k.1 + 1, by omega⟩
          (by dsimp; omega) (by dsimp; omega)
          (by simpa using hleft) hright (by simpa using hdom)).1
      · set jr : Fin n := ⟨n - 1 - (k.1 + 1), by omega⟩
        have hsub1 : (⟨jr.1 - 1, by omega⟩ : Fin n).rev = ⟨k.1 + 2, by omega⟩ := by
          ext; dsimp [Fin.rev, jr]; omega
        have hsub0 : jr.rev = ⟨k.1 + 1, by omega⟩ := by
          ext; dsimp [Fin.rev, jr]; omega
        have hsub2 : (⟨jr.1 + 1, by dsimp [jr]; omega⟩ : Fin n).rev = ⟨k.1, by omega⟩ := by
          ext; dsimp [Fin.rev, jr]; omega
        have hHLr : (actualLatticeStep (revVec q) N : ℤ) ∣ (profileSum (revVec q) : ℤ) := by
          rwa [actualLatticeStep_revVec, profileSum_revVec]
        have hqr : ∀ i : Fin n, 0 < revVec q i := fun i => hq i.rev
        have hsep := peak_separate_left hn hqr hN hHLr jr (by dsimp [jr]; omega)
          (by dsimp [jr]; omega)
          (by unfold revVec; rw [hsub1, hsub0]; exact hright)
          (by unfold revVec; rw [hsub2, hsub0]; exact hleft)
          (by rw [profileSum_revVec]; unfold revVec; rw [hsub1, hsub0]; exact hdom)
        have h2 := hsep.2
        rw [actualLatticeStep_revVec] at h2
        have hdeq : deltaInt (revVec q) ⟨jr.1, by dsimp [jr]; omega⟩ = -deltaInt q k := by
          dsimp [deltaInt, revVec]
          rw [hsub2, hsub0]
          ring
        rwa [hdeq, mul_neg, dvd_neg] at h2
    · have hb := hnp.2 k hpos (by
        by_cases hk1 : k.1 + 1 = n - 1
        · exact Or.inl hk1
        · have hlt : k.1 + 1 < n - 1 := by omega
          refine Or.inr ?_
          have hmod : (⟨(k.1 + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
              ⟨k.1 + 2, by omega⟩ := by ext; exact Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          exact Nat.le_of_not_lt fun h => hpeak ⟨hlt, by simpa using h⟩)
      rwa [betaTerm, if_pos hpos] at hb

private lemma isInteriorSpike_unique {n : ℕ} {q : Fin n → ℕ} {N : ℕ} (hN : 3 ≤ N)
    {j₁ j₂ : Fin n} (h₁ : IsInteriorSpike q N j₁) (h₂ : IsInteriorSpike q N j₂) :
    j₁ = j₂ := by
  by_contra hne
  have hsum := add_le_profileSum q hne
  rcases h₁ with ⟨_, _, hl1, _⟩
  rcases h₂ with ⟨_, _, hl2, _⟩
  have hqj1 : 0 < q j₁ := by
    rcases Nat.eq_zero_or_pos (q j₁) with h0 | hp
    · simp [h0] at hl1
    · exact hp
  have hLpos : 0 < profileSum q := lt_of_lt_of_le hqj1 (le_profileSum q j₁)
  have : 2 * (N - 1) * profileSum q < N * (q j₁ + q j₂) := by
    have := Nat.add_lt_add hl1 hl2
    have hmul : 2 * (N - 1) * profileSum q = (N - 1) * profileSum q + (N - 1) * profileSum q := by
      ring
    rw [Nat.mul_add]
    omega
  have : 2 * (N - 1) * profileSum q < N * profileSum q :=
    lt_of_lt_of_le this (Nat.mul_le_mul_left N hsum)
  have : 2 * (N - 1) < N := (Nat.mul_lt_mul_right hLpos).mp this
  omega

/-- Exact two-regime unique-interior-spike closed form for the support-lattice step `H(q, N)` on
`n >= 4` cells for every positive profile `q` and every sample size `N >= 3`: the support has at
least two elements, `H(q, N)` always divides `L = profileSum q`, at most one interior cell `j` is
an interior spike, `H(q, N) = gcd(L, 2 * N * d_j(q))` when `j` is an interior spike, and
`H(q, N) = s(q, N)` whenever no interior spike exists. -/
theorem actualLatticeStep_eq_of_four_le {n : ℕ} (hn : 4 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ i : Fin n, 0 < q i) {N : ℕ} (hN : 3 ≤ N) :
    2 ≤ (scaledDTVSupport q N).card ∧
      actualLatticeStep q N ∣ profileSum q ∧
      (∀ j₁ j₂ : Fin n, IsInteriorSpike q N j₁ → IsInteriorSpike q N j₂ → j₁ = j₂) ∧
      (∀ j : Fin n, IsInteriorSpike q N j →
        actualLatticeStep q N = Nat.gcd (profileSum q) (2 * N * collapsedEdgeDiffGcd q j)) ∧
      ((∀ j : Fin n, ¬ IsInteriorSpike q N j) →
        actualLatticeStep q N = asymptoticLatticeStep q N) := by
  have hHLz := actualLatticeStep_dvd_profileSum hn hq hN
  have hHL : actualLatticeStep q N ∣ profileSum q := Int.natCast_dvd_natCast.mp hHLz
  have hLpos : 0 < profileSum q := profileSum_pos (by omega) hq
  have hHpos : 0 < actualLatticeStep q N := Nat.pos_of_dvd_of_pos hHL hLpos
  refine ⟨(actualLatticeStep_pos_iff q N).mp hHpos, hHL,
    fun j₁ j₂ h₁ h₂ => isInteriorSpike_unique hN h₁ h₂, ?_, ?_⟩
  · intro j hj
    rcases hj with ⟨hj0, hj1, hdoml, hdomr⟩
    have hj_sp : IsInteriorSpike q N j := ⟨hj0, hj1, hdoml, hdomr⟩
    set L := profileSum q
    set H := actualLatticeStep q N
    set dj := collapsedEdgeDiffGcd q j
    have hmod : (j.1 + 1) % n = j.1 + 1 := Nat.mod_eq_of_lt hj1
    have hqleft : q ⟨j.1 - 1, by omega⟩ < q j :=
      Nat.lt_of_mul_lt_mul_left (a := N) (by omega)
    have hqright : q ⟨j.1 + 1, hj1⟩ < q j :=
      Nat.lt_of_mul_lt_mul_left (a := N) (by omega)
    have hdl_pos : 0 < deltaInt q ⟨j.1 - 1, by omega⟩ := by
      unfold deltaInt
      have hfj : (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j := by ext; dsimp; omega
      dsimp; rw [hfj]; omega
    have hdr_neg : deltaInt q ⟨j.1, by omega⟩ < 0 := by
      unfold deltaInt; dsimp; omega
    have hcoll : deltaInt q ⟨j.1 - 1, by omega⟩ - deltaInt q ⟨j.1, by omega⟩ =
        2 * (q j : ℤ) - (q ⟨j.1 - 1, by omega⟩ : ℤ) - (q ⟨j.1 + 1, hj1⟩ : ℤ) := by
      dsimp [deltaInt]
      have hsub : j.1 - 1 + 1 = j.1 := by omega
      simp only [hsub]
      ring
    refine Nat.dvd_antisymm ?_ ?_
    · refine Nat.dvd_gcd hHL ?_
      have hwj := (vertex_weight_dvd (by omega) hq (by omega) hHLz).2 j
      have hjlt : j.1 < n - 1 := by omega
      simp only [hj0, hjlt, ↓reduceDIte, betaTerm, if_pos hdl_pos, alphaTerm, if_pos hdr_neg]
        at hwj
      have hcw : (H : ℤ) ∣
          2 * (N : ℤ) *
            (2 * (q j : ℤ) - (q ⟨j.1 - 1, by omega⟩ : ℤ) - (q ⟨j.1 + 1, hj1⟩ : ℤ)) := by
        rw [← hcoll]
        exact dvd_eq (hwj) (by ring)
      have hcw_nat : H ∣
          2 * N *
            (2 * (q j : ℤ) - (q ⟨j.1 - 1, by omega⟩ : ℤ) -
              (q ⟨(j.1 + 1) % n, by omega⟩ : ℤ)).natAbs := by
        have hfj1 : (⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨j.1 + 1, hj1⟩ := by
          ext; exact hmod
        rw [hfj1]
        have h := Int.natCast_dvd.mp hcw
        rwa [Int.natAbs_mul, show (2 * (N : ℤ)).natAbs = 2 * N by omega] at h
      set S := (Finset.univ : Finset (Fin (n - 1))).filter fun i => i.1 + 1 ≠ j.1 ∧ i.1 ≠ j.1
      have hrest : H ∣ 2 * N * S.gcd (fun i => (deltaInt q i).natAbs) := by
        have hall : H ∣ S.gcd (fun i => 2 * N * (deltaInt q i).natAbs) := by
          refine Finset.dvd_gcd fun i hi => ?_
          have hfi := (Finset.mem_filter.mp hi).2
          have hd := edge_dvd_unless_spike hn hq hN i fun j' hj' => by
            have := isInteriorSpike_unique hN hj' hj_sp
            subst this
            exact hfi
          have h := Int.natCast_dvd.mp hd
          rwa [Int.natAbs_mul, show (2 * (N : ℤ)).natAbs = 2 * N by omega] at h
        rwa [Finset.gcd_mul_left, normalize_eq] at hall
      exact (Nat.gcd_mul_left (2 * N)
        (2 * (q j : ℤ) - (q ⟨j.1 - 1, by omega⟩ : ℤ) -
          (q ⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : ℤ)).natAbs
        (S.gcd fun i => (deltaInt q i).natAbs)).symm ▸ Nat.dvd_gcd hcw_nat hrest
    · set h := Nat.gcd L (2 * N * dj)
      have hhL : (h : ℤ) ∣ (L : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
      have hhcoll : (h : ℤ) ∣
          2 * (N : ℤ) * (deltaInt q ⟨j.1 - 1, by omega⟩ - deltaInt q ⟨j.1, by omega⟩) := by
        have hd1 : dj ∣
            (2 * (q j : ℤ) - (q ⟨j.1 - 1, by omega⟩ : ℤ) -
              (q ⟨(j.1 + 1) % n, by omega⟩ : ℤ)).natAbs :=
          Nat.gcd_dvd_left _ _
        have hd2 : h ∣
            2 * N *
              (2 * (q j : ℤ) - (q ⟨j.1 - 1, by omega⟩ : ℤ) - (q ⟨j.1 + 1, hj1⟩ : ℤ)).natAbs := by
          have htr := dvd_trans (Nat.gcd_dvd_right L (2 * N * dj))
            (Nat.mul_dvd_mul_left (2 * N) hd1)
          have hfj1 : (⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
              ⟨j.1 + 1, hj1⟩ := by ext; exact hmod
          rwa [hfj1] at htr
        rw [hcoll, Int.natCast_dvd, Int.natAbs_mul,
          show (2 * (N : ℤ)).natAbs = 2 * N by omega]
        exact hd2
      have hhrest : ∀ k : Fin (n - 1), k.1 + 1 ≠ j.1 → k.1 ≠ j.1 →
          (h : ℤ) ∣ 2 * (N : ℤ) * deltaInt q k := by
        intro k hk1 hk2
        have hmem : k ∈ (Finset.univ : Finset (Fin (n - 1))).filter
            (fun i => i.1 + 1 ≠ j.1 ∧ i.1 ≠ j.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk1, hk2⟩
        have hd1 : dj ∣ (deltaInt q k).natAbs :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd hmem)
        have hd2 : h ∣ 2 * N * (deltaInt q k).natAbs :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.mul_dvd_mul_left (2 * N) hd1)
        rw [Int.natCast_dvd, Int.natAbs_mul,
          show (2 * (N : ℤ)).natAbs = 2 * N by omega]
        exact hd2
      refine dvd_actualLatticeStep_of_modEq q N h (baseConst q N) ?_
      intro x hx
      have hmodx := dvd_trans hhL (scaledDTV_mod_profileSum q N x)
      suffices hfs : (h : ℤ) ∣ (Finset.univ : Finset (Fin (n - 1))).sum (edgeFlipTerm q N x) by
        have := dvd_add hmodx hfs
        simp only [sub_add_cancel] at this
        simpa using this.neg_right
      by_cases hxj : x j = N
      · have hxeq : x = spikeVec j N := by
          ext i
          by_cases hij : i = j
          · subst hij; simp [spikeVec, hxj]
          · have := add_le_profileSum x hij
            change x i + x j ≤ Finset.univ.sum x at this
            simp only [spikeVec, hij, ↓reduceIte]
            omega
        rw [hxeq, flipSum_spikeVec (by omega) hq (by omega) j]
        have hjlt : j.1 < n - 1 := by omega
        simp only [hj0, hjlt, ↓reduceDIte, betaTerm, if_pos hdl_pos, alphaTerm, if_pos hdr_neg]
        exact dvd_eq (hhcoll) (by ring)
      · refine Finset.dvd_sum fun k _ => ?_
        have hxjle : x j ≤ N - 1 := by
          have := le_profileSum x j
          change x j ≤ Finset.univ.sum x at this
          omega
        by_cases hk1 : k.1 + 1 = j.1
        · have he : edgeInt q N x k < 0 := by
            dsimp [edgeInt]
            have hkj : (⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ : Fin n) = j := Fin.ext hk1
            have hkjm1 : (⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le n 1)⟩ : Fin n) =
                ⟨j.1 - 1, by omega⟩ := by ext; dsimp; omega
            rw [hkj, hkjm1]
            zify [show 1 ≤ N by omega] at hdoml hxjle
            nlinarith
          have hdp : 0 < deltaInt q k := by
            have hkeq : k = ⟨j.1 - 1, by omega⟩ := by ext; dsimp; omega
            rwa [hkeq]
          simp [edgeFlipTerm, not_lt_of_gt he, not_lt_of_gt hdp]
        · by_cases hk2 : k.1 = j.1
          · have he : 0 < edgeInt q N x k := by
              dsimp [edgeInt]
              have hkj : (⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le n 1)⟩ : Fin n) = j :=
                Fin.ext hk2
              have hkjp1 : (⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ : Fin n) =
                  ⟨j.1 + 1, hj1⟩ := by ext; dsimp; omega
              rw [hkj, hkjp1]
              zify [show 1 ≤ N by omega] at hdomr hxjle
              nlinarith
            have hdn : deltaInt q k < 0 := by
              have hkeq : k = ⟨j.1, by omega⟩ := Fin.ext hk2
              rwa [hkeq]
            simp [edgeFlipTerm, not_lt_of_gt he, not_lt_of_gt hdn]
          · dsimp only [edgeFlipTerm]
            split_ifs
            · exact hhrest k hk1 hk2
            · simpa using (hhrest k hk1 hk2).neg_right
            · exact dvd_zero _
  · intro hno
    exact eq_asymptoticLatticeStep_of_dvd (by omega) hq hHLz fun k =>
      edge_dvd_unless_spike hn hq hN k fun j hj => (hno j hj).elim

/-! ### Part 1 of Open Problem 1: exact characterization of all exceptional pairs `(q, N)` -/

/-- Exact necessary and sufficient characterization of exceptional three-cell pairs `(q, N)`
(`s(q, N) < H(q, N)`) for every positive profile `q : Fin 3 -> Nat` and every `N >= 3`. -/
theorem isExceptionalPair_iff_three {q : Fin 3 → ℕ} (hq : ∀ i : Fin 3, 0 < q i)
    {N : ℕ} (hN : 3 ≤ N) :
    asymptoticLatticeStep q N < actualLatticeStep q N ↔
      ((N - 1) * profileSum q + N * max (q 0) (q 2) < N * q 1 ∧
        asymptoticLatticeStep q N <
          3 * Nat.gcd (profileSum q) (2 * N * (min (q 0) (q 2) + max (q 0) (q 2)))) ∨
      ((N - 1) * profileSum q + N * min (q 0) (q 2) < N * q 1 ∧
        (N - 2) * profileSum q + N * max (q 0) (q 2) < N * q 1 ∧
        N * q 1 ≤ (N - 1) * profileSum q + N * max (q 0) (q 2) ∧
        3 * asymptoticLatticeStep q N ∣ 3 * profileSum q ∧
        3 * asymptoticLatticeStep q N ∣ 6 * N * (min (q 0) (q 2) + max (q 0) (q 2)) ∧
        3 * asymptoticLatticeStep q N ∣
          2 * ((N - 1) * profileSum q + N * max (q 0) (q 2) - N * q 1)) := by
  obtain ⟨_, heq, htri⟩ := actualLatticeStep_eq_three hq hN
  have hspos := (asymptoticLatticeStep_eq_gcd (by omega) hq N).2
  by_cases hA : (N - 1) * profileSum q + N * max (q 0) (q 2) < N * q 1
  · have hH : actualLatticeStep q N =
        3 * Nat.gcd (profileSum q) (2 * N * (min (q 0) (q 2) + max (q 0) (q 2))) := by
      rw [heq, closedFormStepThree, if_pos hA]
    rw [hH]
    constructor
    · exact fun hlt => Or.inl ⟨hA, hlt⟩
    · rintro (⟨_, hlt⟩ | ⟨_, _, hle, _⟩)
      · exact hlt
      · omega
  · by_cases hB : (N - 1) * profileSum q + N * min (q 0) (q 2) < N * q 1 ∧
        (N - 2) * profileSum q + N * max (q 0) (q 2) < N * q 1
    · have hAle : N * q 1 ≤ (N - 1) * profileSum q + N * max (q 0) (q 2) := Nat.le_of_not_lt hA
      have hH : actualLatticeStep q N =
          Nat.gcd (3 * profileSum q)
            (Nat.gcd (6 * N * (min (q 0) (q 2) + max (q 0) (q 2)))
              (2 * ((N - 1) * profileSum q + N * max (q 0) (q 2) - N * q 1))) := by
        rw [heq, closedFormStepThree, if_neg hA, if_pos hB]
      have hor := htri ⟨hB.1, hB.2, hAle⟩
      constructor
      · intro hlt
        rcases hor with hs | h3s
        · omega
        · right
          refine ⟨hB.1, hB.2, hAle, ?_⟩
          have hdvd : 3 * asymptoticLatticeStep q N ∣ actualLatticeStep q N := h3s ▸ dvd_rfl
          rw [hH, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff] at hdvd
          exact ⟨hdvd.1, hdvd.2.1, hdvd.2.2⟩
      · rintro (⟨hA', _⟩ | ⟨_, _, _, hd1, hd2, hd3⟩)
        · exact (hA hA').elim
        · have hdvd : 3 * asymptoticLatticeStep q N ∣ actualLatticeStep q N := by
            rw [hH]
            exact Nat.dvd_gcd hd1 (Nat.dvd_gcd hd2 hd3)
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
    · have hH : actualLatticeStep q N = asymptoticLatticeStep q N := by
        rw [heq, closedFormStepThree, if_neg hA, if_neg hB]
      rw [hH]
      simp only [lt_self_iff_false, false_iff, not_or, not_and]
      exact ⟨fun hA' _ => hA hA', fun h1 h2 _ _ _ _ => hB ⟨h1, h2⟩⟩

/-- Exact necessary and sufficient characterization of exceptional pairs `(q, N)`
(`s(q, N) < H(q, N)`) on `n >= 4` cells for every positive profile `q` and every `N >= 3`: `(q, N)`
is exceptional if and only if some (necessarily unique) interior cell `j` is a two-sided interior
spike whose collapsed divisor satisfies `gcd(L, 2 * N * d_j(q)) > s(q, N)`. -/
theorem isExceptionalPair_iff_of_four_le {n : ℕ} (hn : 4 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ i : Fin n, 0 < q i) {N : ℕ} (hN : 3 ≤ N) :
    asymptoticLatticeStep q N < actualLatticeStep q N ↔
      ∃ j : Fin n, IsInteriorSpike q N j ∧
        Nat.gcd (profileSum q) (2 * N * edgeDiffGcd q) <
          Nat.gcd (profileSum q) (2 * N * collapsedEdgeDiffGcd q j) := by
  obtain ⟨_, _, _, hsp, hnosp⟩ := actualLatticeStep_eq_of_four_le hn hq hN
  have hs := (asymptoticLatticeStep_eq_gcd (by omega) hq N).1
  constructor
  · intro hlt
    by_cases hex : ∃ j : Fin n, IsInteriorSpike q N j
    · obtain ⟨j, hj⟩ := hex
      refine ⟨j, hj, ?_⟩
      rwa [← hs, ← hsp j hj]
    · push Not at hex
      rw [hnosp hex] at hlt
      exact (lt_irrefl _ hlt).elim
  · rintro ⟨j, hj, hlt⟩
    rwa [hs, hsp j hj]

/-! ### Exact dimension-sharp cutoff `c_*(n) = 1 / n` and universal sharp cutoff `c_* = 1 / 3` -/

private lemma no_spike_of_dim_mul_le {n : ℕ} (hn : 3 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ i : Fin n, 0 < q i) {N : ℕ}
    (hmin : ∀ i : Fin n, profileSum q ≤ n * N * q i) :
    ∀ j : Fin n, ∀ k : Fin n, j ≠ k → N * q j ≤ (N - 1) * profileSum q + N * q k := by
  intro j k hjk
  obtain ⟨qmin_idx, _, hqmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin n)) q ⟨j, Finset.mem_univ j⟩
  set m := q qmin_idx
  have hmle : ∀ i : Fin n, m ≤ q i := fun i => hqmin i (Finset.mem_univ i)
  have hcompl : (n - 1) * m ≤ profileSum q - q j := by
    have hsum : profileSum q = q j + (Finset.univ.erase j).sum q := by
      change Finset.univ.sum q = _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hcard : (Finset.univ.erase j).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hge : (n - 1) * m ≤ (Finset.univ.erase j).sum q := by
      rw [← hcard, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i _ => hmle i
    omega
  have hsum_nm : n * m ≤ profileSum q - q j + q k := by
    have hkm : m ≤ q k := hmle k
    have : n * m = (n - 1) * m + m := by
      cases n with
      | zero => omega
      | succ t => simp [Nat.succ_mul]
    omega
  have hLle : profileSum q ≤ N * (profileSum q - q j + q k) := by
    calc profileSum q ≤ n * N * m := hmin qmin_idx
      _ = N * (n * m) := by ring
      _ ≤ N * (profileSum q - q j + q k) := Nat.mul_le_mul_left N hsum_nm
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hqjle : q j ≤ profileSum q := le_profileSum q j
    have : (N - 1) * profileSum q + profileSum q = N * profileSum q := by
      cases N with
      | zero => omega
      | succ t => simp [Nat.succ_mul]
    have : N * (profileSum q - q j + q k) = N * profileSum q - N * q j + N * q k := by
      rw [Nat.mul_add, Nat.mul_sub_left_distrib]
    have : N * q j ≤ N * profileSum q := Nat.mul_le_mul_left N hqjle
    omega

/-- Exact per-dimension sharp sufficiency theorem: for every `n >= 3`, every primitive positive
profile `q : Fin n -> Nat`, and every sample size `N >= 3`, if `N * min_i r_i >= 1 / n` (where
`r_i = q_i / L`), then the support of `V` has at least two elements and `H(q, N) = s(q, N)`. -/
theorem actualLatticeStep_eq_of_inv_dim_le {n : ℕ} (hn : 3 ≤ n) {q : Fin n → ℕ}
    (hq : IsPrimitivePosProfile q) {N : ℕ} (hN : 3 ≤ N)
    (hbound : ∀ i : Fin n, (1 : ℝ) / (n : ℝ) ≤ (N : ℝ) * ((q i : ℝ) / (profileSum q : ℝ))) :
    2 ≤ (scaledDTVSupport q N).card ∧
      actualLatticeStep q N = asymptoticLatticeStep q N := by
  have hLpos : (0 : ℝ) < (profileSum q : ℝ) :=
    Nat.cast_pos.mpr (profileSum_pos (by omega) hq.1)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmin : ∀ i : Fin n, profileSum q ≤ n * N * q i := by
    intro i
    have hi := hbound i
    rw [div_le_iff₀ hnpos] at hi
    have hmul : (1 : ℝ) * (profileSum q : ℝ) ≤
        (N : ℝ) * ((q i : ℝ) / (profileSum q : ℝ)) * (n : ℝ) * (profileSum q : ℝ) :=
      mul_le_mul_of_nonneg_right hi (le_of_lt hLpos)
    have hsimp : (N : ℝ) * ((q i : ℝ) / (profileSum q : ℝ)) * (n : ℝ) * (profileSum q : ℝ) =
        ((n * N * q i : ℕ) : ℝ) := by
      push_cast
      field_simp [ne_of_gt hLpos]
    rw [one_mul, hsimp] at hmul
    exact_mod_cast hmul
  have hnosp := no_spike_of_dim_mul_le hn hq.1 hmin
  by_cases hn3 : n = 3
  · subst hn3
    obtain ⟨hcard, heq, _⟩ := actualLatticeStep_eq_three hq.1 hN
    refine ⟨hcard, ?_⟩
    rw [heq, closedFormStepThree]
    have h0 : N * q 1 ≤ (N - 1) * profileSum q + N * q 0 :=
      hnosp 1 0 (fun h => Nat.one_ne_zero (congrArg Fin.val h))
    have h2 : N * q 1 ≤ (N - 1) * profileSum q + N * q 2 :=
      hnosp 1 2 (fun h => by have := congrArg Fin.val h; change 1 = 2 at this; omega)
    have hminle : N * q 1 ≤ (N - 1) * profileSum q + N * min (q 0) (q 2) := by
      rcases min_choice (q 0) (q 2) with h | h <;> rw [h] <;> assumption
    have hmaxle : N * q 1 ≤ (N - 1) * profileSum q + N * max (q 0) (q 2) := by
      rcases max_choice (q 0) (q 2) with h | h <;> rw [h] <;> assumption
    rw [if_neg (by omega), if_neg (by omega)]
  · obtain ⟨hcard, _, _, _, heq⟩ := actualLatticeStep_eq_of_four_le (by omega) hq.1 hN
    refine ⟨hcard, heq fun j hj => ?_⟩
    rcases hj with ⟨hj0, _, hl, _⟩
    have hle := hnosp j ⟨j.1 - 1, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    omega

/-- Exact calculation for the Banic-Elezovic extremal three-cell family `q = (1, 3 * N - 1, 1)`
(`N >= 3`, p. 11 and p. 21): `H(q, N) = 3 * gcd(4, N - 1)`, `s(q, N) = gcd(2, N + 1)`, and
`s(q, N) < H(q, N)` for every `N >= 3` (with `N * min_i r_i = N / (3 * N + 1) -> 1 / 3`). -/
theorem banic_elezovic_family_three {N : ℕ} (hN : 3 ≤ N) :
    let q : Fin 3 → ℕ := fun i => if i.1 = 1 then 3 * N - 1 else 1
    IsPrimitivePosProfile q ∧
      profileSum q = 3 * N + 1 ∧
      asymptoticLatticeStep q N = Nat.gcd 2 (N + 1) ∧
      actualLatticeStep q N = 3 * Nat.gcd 4 (N - 1) ∧
      asymptoticLatticeStep q N < actualLatticeStep q N := by
  intro q
  have hpos : ∀ i : Fin 3, 0 < q i := by
    intro i; fin_cases i <;> dsimp [q, vec3] <;> omega
  have hprim : IsPrimitivePosProfile q := by
    refine ⟨hpos, Nat.dvd_one.mp ?_⟩
    simpa [q, vec3] using Finset.gcd_dvd (f := q) (Finset.mem_univ (0 : Fin 3))
  have hL : profileSum q = 3 * N + 1 := by
    rw [profileSum_three]; dsimp [q, vec3]; omega
  have he : edgeDiffGcd q = 3 * N - 2 := by
    have hd0 : ((q 1 : ℤ) - (q 0 : ℤ)).natAbs = 3 * N - 2 := by
      dsimp [q, vec3]; omega
    have hd1 : ((q 2 : ℤ) - (q 1 : ℤ)).natAbs = 3 * N - 2 := by
      dsimp [q, vec3]; omega
    refine Nat.dvd_antisymm ?_ ?_
    · have hd := Finset.gcd_dvd (f := fun j : Fin (3 - 1) =>
        ((q ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
          (q ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le 3 1)⟩ : ℤ)).natAbs)
        (Finset.mem_univ ⟨0, by omega⟩)
      have he0 : ((q ⟨1, by omega⟩ : ℤ) - (q ⟨0, by omega⟩ : ℤ)).natAbs = 3 * N - 2 := by
        dsimp [q]; omega
      exact he0 ▸ hd
    · refine Finset.dvd_gcd fun j _ => ?_
      fin_cases j
      · exact hd0 ▸ dvd_rfl
      · exact hd1 ▸ dvd_rfl
  have hs : asymptoticLatticeStep q N = Nat.gcd 2 (N + 1) := by
    rw [(asymptoticLatticeStep_eq_gcd (by omega) hpos N).1, hL, he]
    refine Nat.dvd_antisymm ?_ ?_
    · set d := Nat.gcd (3 * N + 1) (2 * N * (3 * N - 2))
      have hd1 : (d : ℤ) ∣ 3 * (N : ℤ) + 1 := by
        exact_mod_cast Nat.gcd_dvd_left (3 * N + 1) (2 * N * (3 * N - 2))
      have hd2 : (d : ℤ) ∣ 2 * (N : ℤ) * (3 * (N : ℤ) - 2) := by
        have hz := Int.natCast_dvd_natCast.mpr
          (Nat.gcd_dvd_right (3 * N + 1) (2 * N * (3 * N - 2)))
        zify [show 2 ≤ 3 * N by omega] at hz
        exact_mod_cast hz
      have hd6N : (d : ℤ) ∣ 6 * (N : ℤ) := by
        exact dvd_eq (dvd_sub (dvd_mul_of_dvd_left hd1 (2 * (N : ℤ))) hd2) (by ring)
      have hd2 : (d : ℤ) ∣ 2 := by
        exact dvd_eq (dvd_sub (dvd_mul_of_dvd_left hd1 2) hd6N) (by ring)
      have hdn : d ∣ 2 := Int.natCast_dvd_natCast.mp hd2
      refine Nat.dvd_gcd hdn ?_
      have : (d : ℤ) ∣ (N : ℤ) + 1 := by
        have : (N : ℤ) + 1 = (3 * (N : ℤ) + 1) - (N : ℤ) * 2 := by ring
        rw [this]
        exact dvd_sub hd1 (dvd_mul_of_dvd_right hd2 _)
      exact Int.natCast_dvd_natCast.mp (by exact_mod_cast this)
    · set d := Nat.gcd 2 (N + 1)
      have hd2 : (d : ℤ) ∣ 2 := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
      have hdn1 : (d : ℤ) ∣ (N : ℤ) + 1 := by
        exact_mod_cast Nat.gcd_dvd_right 2 (N + 1)
      have hdL : d ∣ 3 * N + 1 := by
        refine Int.natCast_dvd_natCast.mp ?_
        have : ((3 * N + 1 : ℕ) : ℤ) = ((N : ℤ) + 1) + (N : ℤ) * 2 := by push_cast; ring
        rw [this]
        exact dvd_add hdn1 (dvd_mul_of_dvd_right hd2 _)
      exact Nat.dvd_gcd hdL (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_left 2 (N + 1)) N) _)
  have hH : actualLatticeStep q N = 3 * Nat.gcd 4 (N - 1) := by
    rw [(actualLatticeStep_eq_three hpos hN).2.1, closedFormStepThree, hL]
    have hq0 : q 0 = 1 := by simp [q]
    have hq1 : q 1 = 3 * N - 1 := by simp [q]
    have hq2 : q 2 = 1 := by simp [q]
    rw [hq0, hq1, hq2, min_self, max_self]
    have hcond : (N - 1) * (3 * N + 1) + N * 1 < N * (3 * N - 1) := by
      zify [show 1 ≤ N by omega, show 1 ≤ 3 * N by omega]
      linarith
    rw [if_pos hcond]
    congr 1
    refine Nat.dvd_antisymm ?_ ?_
    · set d := Nat.gcd (3 * N + 1) (2 * N * (1 + 1))
      have hd1 : (d : ℤ) ∣ 3 * (N : ℤ) + 1 := by
        exact_mod_cast Nat.gcd_dvd_left (3 * N + 1) (2 * N * (1 + 1))
      have hd2 : (d : ℤ) ∣ 4 * (N : ℤ) := by
        have hz := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (3 * N + 1) (2 * N * (1 + 1)))
        push_cast at hz
        exact dvd_eq (hz) (by ring)
      have hdn1 : (d : ℤ) ∣ (N : ℤ) - 1 := by
        exact dvd_eq (dvd_sub hd2 hd1) (by ring)
      have hd4 : (d : ℤ) ∣ 4 := by
        exact dvd_eq (dvd_sub hd1 (dvd_mul_of_dvd_left hdn1 3)) (by ring)
      refine Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hd4) ?_
      refine Int.natCast_dvd_natCast.mp ?_
      zify [show 1 ≤ N by omega]
      exact hdn1
    · set d := Nat.gcd 4 (N - 1)
      have hd4 : (d : ℤ) ∣ 4 := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
      have hdn1 : (d : ℤ) ∣ (N : ℤ) - 1 := by
        have hz := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right 4 (N - 1))
        zify [show 1 ≤ N by omega] at hz
        exact hz
      have hdL : d ∣ 3 * N + 1 := by
        refine Int.natCast_dvd_natCast.mp ?_
        have : ((3 * N + 1 : ℕ) : ℤ) = 3 * ((N : ℤ) - 1) + 4 := by push_cast; ring
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_right hdn1 3) hd4
      have hdR : d ∣ 2 * N * (1 + 1) := by
        rw [show 2 * N * (1 + 1) = 4 * N by ring]
        exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) N
      exact Nat.dvd_gcd hdL hdR
  refine ⟨hprim, hL, hs, hH, ?_⟩
  rw [hs, hH]
  have hle : Nat.gcd 2 (N + 1) ≤ 2 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  have hge : 1 ≤ Nat.gcd 4 (N - 1) := Nat.gcd_pos_of_pos_left _ (by omega)
  omega

private lemma two_adic_decomp :
    ∀ n : ℕ, 1 ≤ n → ∃ e u : ℕ, n = 2 ^ e * u ∧ u % 2 = 1 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h m ih =>
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · obtain ⟨e, u, heq, hu⟩ := ih (m / 2) (by omega) (by omega)
        refine ⟨e + 1, u, ?_, hu⟩
        have : m = 2 * (m / 2) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)).symm
        rw [this, heq, pow_succ]
        ring
      · exact ⟨0, m, by simp, h1⟩

/-- Uniform high-dimensional sharpness family for every `n >= 4`: writing `n = 2^e * u` with `u`
odd and taking `N >= 3` with `u * N = 3 (mod 4)`, the single-spike profile
`q = (1, n * N - n + 1 + 2^e, 1, ..., 1)` is primitive and positive with total `L = n * N + 2^e`,
ratio `N * min_i r_i = N / (n * N + 2^e) -> 1 / n`, and doubled true step `H(q, N) = 2 * s(q, N)`.
At `k = 0` this recovers `(1, 13, 1, 1)` for `n = 4, N = 3` and `(1, 12, 1, 1, 1)` for `n = 5,
N = 3`. -/
private lemma high_dim_sharpness_family {n e u N : ℕ} (hn : 4 ≤ n) (hdecomp : n = 2 ^ e * u)
    (hu : u % 2 = 1) (hN : 3 ≤ N) (hmod4 : (u * N) % 4 = 3) :
    let M := n * N - n + 1 + 2 ^ e
    let q : Fin n → ℕ := fun i => if i.1 = 1 then M else 1
    IsPrimitivePosProfile q ∧
      profileSum q = n * N + 2 ^ e ∧
      (∀ i : Fin n, 1 ≤ q i) ∧
      actualLatticeStep q N = 2 * asymptoticLatticeStep q N ∧
      asymptoticLatticeStep q N < actualLatticeStep q N := by
  intro M q
  have h2epos : 0 < 2 ^ e := Nat.pos_of_ne_zero (by positivity)
  have h2ele : 2 ^ e ≤ n := by
    rw [hdecomp]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hnle : n ≤ n * N := Nat.le_mul_of_pos_right n (by omega)
  have hMge : 2 ≤ M := by dsimp [M]; omega
  have hpos : ∀ i : Fin n, 0 < q i := by
    intro i; dsimp [q]; split_ifs <;> omega
  have hprim : IsPrimitivePosProfile q := by
    refine ⟨hpos, Nat.dvd_one.mp ?_⟩
    simpa [q] using Finset.gcd_dvd (f := q) (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
  have hL : profileSum q = n * N + 2 ^ e := by
    let i1 : Fin n := ⟨1, by omega⟩
    change Finset.univ.sum q = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1)]
    have her : (Finset.univ.erase i1).sum q = n - 1 := by
      have hconst : ∀ i ∈ Finset.univ.erase i1, q i = 1 := by
        intro i hi
        have hne : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [q, hne]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i1), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    have hq1 : q i1 = M := by simp [q, i1]
    change q i1 + (Finset.univ.erase i1).sum q = _
    rw [hq1, her]
    dsimp [M]
    omega
  have hsp : IsInteriorSpike q N ⟨1, by omega⟩ := by
    have hineq : (N - 1) * (n * N + 2 ^ e) + N * 1 < N * M := by
      dsimp only [M]
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ e := pow_pos (by norm_num) e
      zify [show 1 ≤ N by omega, hnle]
      linarith
    refine ⟨by dsimp; omega, by dsimp; omega, ?_, ?_⟩
    · simpa [hL, q] using hineq
    · simpa [hL, q] using hineq
  have he : edgeDiffGcd q = M - 1 := by
    refine Nat.dvd_antisymm ?_ ?_
    · have hd := Finset.gcd_dvd (f := fun j : Fin (n - 1) =>
        ((q ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
          (q ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : ℤ)).natAbs)
        (Finset.mem_univ ⟨0, by omega⟩)
      have hval : ((q ⟨1, by omega⟩ : ℤ) - (q ⟨0, by omega⟩ : ℤ)).natAbs = M - 1 := by
        simp [q]; omega
      exact hval ▸ hd
    · refine Finset.dvd_gcd fun j _ => ?_
      by_cases hj0 : j.1 = 0
      · have : ((q ⟨j.1 + 1, by omega⟩ : ℤ) - (q ⟨j.1, by omega⟩ : ℤ)).natAbs = M - 1 := by
          simp [q, hj0]; omega
        rw [this]
      · by_cases hj1 : j.1 = 1
        · have : ((q ⟨j.1 + 1, by omega⟩ : ℤ) - (q ⟨j.1, by omega⟩ : ℤ)).natAbs = M - 1 := by
            simp [q, hj1]; omega
          rw [this]
        · have h1 : j.1 + 1 ≠ 1 := by omega
          have : ((q ⟨j.1 + 1, by omega⟩ : ℤ) - (q ⟨j.1, by omega⟩ : ℤ)).natAbs = 0 := by
            dsimp only [q]; rw [if_neg h1, if_neg hj1]; simp
          rw [this]
          exact Nat.dvd_zero _
  have hdj : collapsedEdgeDiffGcd q ⟨1, by omega⟩ = 2 * (M - 1) := by
    dsimp only [collapsedEdgeDiffGcd]
    have hmod : (1 + 1) % n = 2 := Nat.mod_eq_of_lt (by omega)
    have hfirst : (2 * (q ⟨1, by omega⟩ : ℤ) - (q ⟨0, by omega⟩ : ℤ) -
        (q ⟨(1 + 1) % n, by omega⟩ : ℤ)).natAbs = 2 * (M - 1) := by
      simp only [hmod, q, ↓reduceIte, show (0 : ℕ) ≠ 1 by omega, show (2 : ℕ) ≠ 1 by omega]
      omega
    have hsecond : (((Finset.univ : Finset (Fin (n - 1))).filter
        fun i => i.1 + 1 ≠ 1 ∧ i.1 ≠ 1).gcd fun i =>
          ((q ⟨i.1 + 1, by omega⟩ : ℤ) - (q ⟨i.1, by omega⟩ : ℤ)).natAbs) = 0 := by
      rw [Finset.gcd_eq_zero_iff]
      intro i hi
      have hf := (Finset.mem_filter.mp hi).2
      have h1 : i.1 + 1 ≠ 1 := hf.1
      have h2 : i.1 ≠ 1 := hf.2
      dsimp only [q]; rw [if_neg h1, if_neg h2]; simp
    rw [hfirst, hsecond, Nat.gcd_zero_right]
  have hHval : actualLatticeStep q N = Nat.gcd (profileSum q) (4 * N * (M - 1)) := by
    rw [(actualLatticeStep_eq_of_four_le hn hpos hN).2.2.2.1 ⟨1, by omega⟩ hsp, hdj]
    congr 1
    ring
  have hsval : asymptoticLatticeStep q N = Nat.gcd (profileSum q) (2 * N * (M - 1)) := by
    rw [(asymptoticLatticeStep_eq_gcd (by omega) hpos N).1, he]
  have hNodd : N % 2 = 1 := by
    by_contra hne
    have hNe : N % 2 = 0 := by omega
    have : (u * N) % 2 = 0 := by
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hNe
      rw [ht, show u * (2 * t) = 2 * (u * t) by ring, Nat.mul_mod_right]
    omega
  have hM1eq : M - 1 = 2 ^ e * (u * (N - 1) + 1) := by
    have hM1 : M - 1 = n * (N - 1) + 2 ^ e := by
      have h1 : M = (n * N - n + 2 ^ e) + 1 := by dsimp only [M]; omega
      rw [h1, Nat.add_sub_cancel, Nat.mul_sub_left_distrib, mul_one]
    rw [hM1, hdecomp]
    ring
  have hw_odd : (u * (N - 1) + 1) % 2 = 1 := by
    have : (N - 1) % 2 = 0 := by omega
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero this
    rw [ht, show u * (2 * t) + 1 = 2 * (u * t) + 1 by ring]
    omega
  have hLeq : profileSum q = 2 ^ (e + 2) * ((u * N + 1) / 4) := by
    have h4 : 4 ∣ u * N + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    rw [hL, hdecomp]
    have : 2 ^ e * u * N + 2 ^ e = 2 ^ e * (u * N + 1) := by ring
    set Q := (u * N + 1) / 4
    have hQ : u * N + 1 = 4 * Q := (Nat.mul_div_cancel' h4).symm
    have h22 : 2 ^ (e + 2) = 2 ^ e * 4 := by rw [pow_add]; rfl
    rw [this, hQ, h22]
    ring
  have hH2s : actualLatticeStep q N = 2 * asymptoticLatticeStep q N := by
    rw [hHval, hsval, hLeq, hM1eq]
    set Q := (u * N + 1) / 4
    set W := N * (u * (N - 1) + 1)
    have hWodd : W % 2 = 1 := by
      dsimp [W]
      rw [Nat.mul_mod, hNodd, hw_odd]
    have hcop : Nat.Coprime 2 W :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have hr1 : 4 * N * (2 ^ e * (u * (N - 1) + 1)) = 2 ^ (e + 2) * W := by
      dsimp [W]; rw [pow_add]; ring
    have hr2 : 2 * N * (2 ^ e * (u * (N - 1) + 1)) = 2 ^ (e + 1) * W := by
      dsimp [W]; rw [pow_succ]; ring
    have hl2 : 2 ^ (e + 2) * Q = 2 ^ (e + 1) * (2 * Q) := by
      rw [show e + 2 = (e + 1) + 1 by omega, pow_succ]; ring
    rw [hr1, Nat.gcd_mul_left, hr2, hl2, Nat.gcd_mul_left,
      hcop.gcd_mul_left_cancel Q]
    ring
  have hspos := (asymptoticLatticeStep_eq_gcd (by omega) hpos N).2
  exact ⟨hprim, hL, fun i => hpos i, hH2s, by omega⟩

/-- Exact per-dimension optimality of `c_*(n) = 1 / n` for every `n >= 3`: for every `c < 1 / n`
and every lower bound `N_min >= 3`, there exist `N >= N_min` and a primitive positive profile
`q : Fin n -> Nat` with `N * min_i r_i > c` and `s(q, N) < H(q, N)`. -/
theorem exists_exceptional_gt_of_lt_inv_dim (n : ℕ) (hn : 3 ≤ n) (c : ℝ)
    (hc : c < (1 : ℝ) / (n : ℝ)) (Nmin : ℕ) :
    ∃ (N : ℕ) (q : Fin n → ℕ),
      max 3 Nmin ≤ N ∧
        IsPrimitivePosProfile q ∧
        (∀ i : Fin n, c < (N : ℝ) * ((q i : ℝ) / (profileSum q : ℝ))) ∧
        asymptoticLatticeStep q N < actualLatticeStep q N := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgap : (0 : ℝ) < 1 - c * (n : ℝ) := by
    have := (lt_div_iff₀ hnpos).mp hc
    linarith
  have hratio : ∀ (N B : ℕ), 0 < B → (max 0 c) * (B : ℝ) < (N : ℝ) * (1 - c * (n : ℝ)) →
      ∀ q : Fin n → ℕ, profileSum q = n * N + B → (∀ i : Fin n, 1 ≤ q i) →
      ∀ i : Fin n, c < (N : ℝ) * ((q i : ℝ) / (profileSum q : ℝ)) := by
    intro N B hB hNB q hL hq1 i
    have hLpos : (0 : ℝ) < (profileSum q : ℝ) := by
      rw [hL]; exact Nat.cast_pos.mpr (by omega)
    have hcb : c * (B : ℝ) ≤ max 0 c * (B : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right 0 c) (Nat.cast_nonneg B)
    have hclt : c * (profileSum q : ℝ) < (N : ℝ) := by
      rw [hL]; push_cast; linarith
    have h1le : (1 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq1 i
    have hNle : (N : ℝ) ≤ (N : ℝ) * (q i : ℝ) := by
      exact le_mul_of_one_le_right (Nat.cast_nonneg N) h1le
    rw [mul_div_assoc', lt_div_iff₀ hLpos]
    linarith
  by_cases hn3 : n = 3
  · subst hn3
    obtain ⟨K, hK⟩ := exists_nat_gt (max 0 c * 1 / (1 - c * (3 : ℝ)))
    set N := max (max 3 Nmin) K
    have hN3 : 3 ≤ N := le_trans (le_max_left 3 Nmin) (le_max_left _ _)
    have hNK : (max 0 c) * (1 : ℕ) < (N : ℝ) * (1 - c * ((3 : ℕ) : ℝ)) := by
      have hKle : (K : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      have h1 := (div_lt_iff₀ hgap).mp hK
      push_cast at h1 ⊢
      nlinarith
    obtain ⟨hprim, hL, _, _, hlt⟩ := banic_elezovic_family_three hN3
    refine ⟨N, fun i : Fin 3 => if i.1 = 1 then 3 * N - 1 else 1,
      le_max_left _ _, hprim, ?_, hlt⟩
    refine hratio N 1 Nat.one_pos hNK _ hL ?_
    intro i; fin_cases i <;> dsimp <;> omega
  · have hn4 : 4 ≤ n := by omega
    obtain ⟨e, u, hdecomp, hu⟩ := two_adic_decomp n (by omega)
    set u0 : ℕ := if u % 4 = 1 then 3 else 1
    have hu0mod : (u * u0) % 4 = 3 := by
      have : u % 4 = 1 ∨ u % 4 = 3 := by omega
      dsimp [u0]
      rcases this with h1 | h3
      · rw [if_pos h1, Nat.mul_mod, h1]
      · rw [if_neg (by omega), Nat.mul_mod, h3]
    obtain ⟨K, hK⟩ := exists_nat_gt (max 0 c * ((2 ^ e : ℕ) : ℝ) / (1 - c * (n : ℝ)))
    set N := 4 * (max (max 3 Nmin) K) + u0
    have hNge : max 3 Nmin ≤ N := by omega
    have hN3 : 3 ≤ N := le_trans (le_max_left 3 Nmin) hNge
    have hmod4 : (u * N) % 4 = 3 := by
      dsimp [N]
      rw [Nat.mul_add, show u * (4 * max (max 3 Nmin) K) = 4 * (u * max (max 3 Nmin) K) by ring,
        Nat.mul_add_mod, hu0mod]
    have hNK : max 0 c * ((2 ^ e : ℕ) : ℝ) < (N : ℝ) * (1 - c * (n : ℝ)) := by
      have hKle : (K : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
      have h1 := (div_lt_iff₀ hgap).mp hK
      nlinarith
    obtain ⟨hprim, hL, hq1, _, hlt⟩ := high_dim_sharpness_family hn4 hdecomp hu hN3 hmod4
    refine ⟨N, fun i => if i.1 = 1 then n * N - n + 1 + 2 ^ e else 1, hNge, hprim, ?_, hlt⟩
    exact hratio N (2 ^ e) (by positivity) hNK _ hL hq1

/-- Exact universal sharp constant `c_* = 1 / 3` for Banic and Elezovic's Open Problem 1
(Section 6, p. 21): `N * min_i r_i >= 1 / 3` implies `H(q, N) = s(q, N)` (with support size at
least `2`) for every `n >= 3`, every primitive positive profile `q : Fin n -> Nat`, and every
`N >= 3`. -/
theorem actualLatticeStep_eq_of_one_third_le {n : ℕ} (hn : 3 ≤ n) {q : Fin n → ℕ}
    (hq : IsPrimitivePosProfile q) {N : ℕ} (hN : 3 ≤ N)
    (hbound : ∀ i : Fin n, (1 : ℝ) / 3 ≤ (N : ℝ) * ((q i : ℝ) / (profileSum q : ℝ))) :
    2 ≤ (scaledDTVSupport q N).card ∧
      actualLatticeStep q N = asymptoticLatticeStep q N := by
  refine actualLatticeStep_eq_of_inv_dim_le hn hq hN fun i => le_trans ?_ (hbound i)
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)

/-- Global optimality of `c_* = 1 / 3`: no constant `c < 1 / 3` suffices across all `n >= 3`,
primitive positive profiles `q`, and sample sizes `N >= 3`. -/
theorem not_universal_of_lt_one_third (c : ℝ) (hc : c < (1 : ℝ) / 3) :
    ¬ ∀ (n : ℕ), 3 ≤ n →
        ∀ (q : Fin n → ℕ), IsPrimitivePosProfile q →
          ∀ (N : ℕ), 3 ≤ N →
            (∀ i : Fin n, c ≤ (N : ℝ) * ((q i : ℝ) / (profileSum q : ℝ))) →
            actualLatticeStep q N = asymptoticLatticeStep q N := by
  intro hall
  obtain ⟨N, q, hN, hprim, hgt, hlt⟩ :=
    exists_exceptional_gt_of_lt_inv_dim 3 le_rfl c (by simpa using hc) 3
  have heq := hall 3 le_rfl q hprim N (le_trans (le_max_left 3 3) hN)
    (fun i => le_of_lt (hgt i))
  omega

/-! ### Part 2 of Open Problem 1: exact specification and sharp bound for `N_*(q)` -/

/-- Exact specification and sharp `O(L / (n * min_i q_i))` bound for the onset threshold
`N_*(q) = onsetThreshold q` of Section 6, Problem 1 (p. 21): for every `n >= 3` and every
primitive positive profile `q : Fin n -> Nat`, `N_*(q)` is a well-defined positive integer,
`H(q, N) = s(q, N)` (with support size at least `2`) holds for all `N >= N_*(q)`, `N_*(q)` is the
least positive integer with this property, and for every positive lower bound `m <= q_i` one has
`N_*(q) <= max 3 ((L + n * m - 1) / (n * m))`, improving Theorem 3.1(c)'s `N_0 = (4 * n - 2) * L /
min_i q_i` by a factor of order `n^2`. -/
theorem onsetThreshold_spec {n : ℕ} (hn : 3 ≤ n) {q : Fin n → ℕ}
    (hq : IsPrimitivePosProfile q) :
    1 ≤ onsetThreshold q ∧
      (∀ N : ℕ, onsetThreshold q ≤ N →
        2 ≤ (scaledDTVSupport q N).card ∧ actualLatticeStep q N = asymptoticLatticeStep q N) ∧
      (∀ M : ℕ, 1 ≤ M →
        (∀ N : ℕ, M ≤ N →
          2 ≤ (scaledDTVSupport q N).card ∧ actualLatticeStep q N = asymptoticLatticeStep q N) →
        onsetThreshold q ≤ M) ∧
      (2 ≤ onsetThreshold q →
        (scaledDTVSupport q (onsetThreshold q - 1)).card < 2 ∨
          asymptoticLatticeStep q (onsetThreshold q - 1) <
            actualLatticeStep q (onsetThreshold q - 1)) ∧
      (∀ m : ℕ, 0 < m → (∀ i : Fin n, m ≤ q i) →
        onsetThreshold q ≤ max 3 ((profileSum q + n * m - 1) / (n * m))) := by
  set S : Set ℕ := {M : ℕ | 1 ≤ M ∧
    ∀ N : ℕ, M ≤ N →
      2 ≤ (scaledDTVSupport q N).card ∧ actualLatticeStep q N = asymptoticLatticeStep q N}
  have hmem : ∀ m : ℕ, 0 < m → (∀ i : Fin n, m ≤ q i) →
      max 3 ((profileSum q + n * m - 1) / (n * m)) ∈ S := by
    intro m hm hmle
    set M := max 3 ((profileSum q + n * m - 1) / (n * m))
    refine ⟨by omega, fun N hNM => ?_⟩
    have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hNM
    have hnm_pos : 0 < n * m := Nat.mul_pos (by omega) hm
    have hceil : profileSum q ≤ ((profileSum q + n * m - 1) / (n * m)) * (n * m) := by
      have hdiv := Nat.div_add_mod (profileSum q + n * m - 1) (n * m)
      have hmod := Nat.mod_lt (profileSum q + n * m - 1) hnm_pos
      rw [mul_comm]
      omega
    have hLle : ∀ i : Fin n, profileSum q ≤ n * N * q i := fun i =>
      calc profileSum q
          ≤ ((profileSum q + n * m - 1) / (n * m)) * (n * m) := hceil
        _ ≤ N * (n * m) := Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) hNM)
        _ = n * N * m := by ring
        _ ≤ n * N * q i := Nat.mul_le_mul_left _ (hmle i)
    refine actualLatticeStep_eq_of_inv_dim_le hn hq hN3 fun i => ?_
    have hLpos : (0 : ℝ) < (profileSum q : ℝ) :=
      Nat.cast_pos.mpr (profileSum_pos (by omega) hq.1)
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [mul_div_assoc', div_le_div_iff₀ hnpos hLpos, one_mul]
    have hi : (profileSum q : ℝ) ≤ ((n * N * q i : ℕ) : ℝ) := by exact_mod_cast hLle i
    push_cast at hi
    linarith
  have hne : S.Nonempty := ⟨_, hmem 1 Nat.one_pos fun i => hq.1 i⟩
  have hcs : onsetThreshold q ∈ S := Nat.sInf_mem hne
  refine ⟨hcs.1, hcs.2, fun M hM1 hMall => Nat.sInf_le ⟨hM1, hMall⟩, ?_,
    fun m hm hmle => Nat.sInf_le (hmem m hm hmle)⟩
  intro h2
  have hnot : onsetThreshold q - 1 ∉ S := fun hm =>
    not_le_of_gt (show onsetThreshold q - 1 < onsetThreshold q by omega) (Nat.sInf_le hm)
  by_contra hgood
  push Not at hgood
  rcases hgood with ⟨hcard, hle⟩
  have hpos : 0 < actualLatticeStep q (onsetThreshold q - 1) :=
    (actualLatticeStep_pos_iff q _).mpr hcard
  have hdvd := asymptoticLatticeStep_dvd_actualLatticeStep (by omega) q (onsetThreshold q - 1)
  have heq : actualLatticeStep q (onsetThreshold q - 1) =
      asymptoticLatticeStep q (onsetThreshold q - 1) :=
    le_antisymm hle (Nat.le_of_dvd hpos hdvd)
  refine hnot ⟨by omega, fun N hN => ?_⟩
  rcases eq_or_lt_of_le hN with rfl | hlt
  · exact ⟨hcard, heq⟩
  · exact hcs.2 N (by omega)

private lemma example_coincidence_three :
    onsetThreshold (fun i : Fin 3 => if i.1 = 1 then 25 else 1) = 2 ∧
    ∀ N : ℕ, 2 ≤ N →
      actualLatticeStep (fun i : Fin 3 => if i.1 = 1 then 25 else 1) N =
        asymptoticLatticeStep (fun i : Fin 3 => if i.1 = 1 then 25 else 1) N := by
  set q := (fun i : Fin 3 => if i.1 = 1 then 25 else 1)
  have hpos : ∀ i : Fin 3, 0 < q i := by intro i; fin_cases i <;> dsimp [q, vec3] <;> omega
  have hprim : IsPrimitivePosProfile q := by
    refine ⟨hpos, Nat.dvd_one.mp ?_⟩
    simpa [q, vec3] using Finset.gcd_dvd (f := q) (Finset.mem_univ (0 : Fin 3))
  have hL : profileSum q = 27 := by rw [profileSum_three]; rfl
  have he : edgeDiffGcd q = 24 := by
    refine Nat.dvd_antisymm ?_ ?_
    · have hd := Finset.gcd_dvd (f := fun j : Fin (3 - 1) =>
        ((q ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
          (q ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le 3 1)⟩ : ℤ)).natAbs)
        (Finset.mem_univ ⟨0, by omega⟩)
      have he0 : ((q ⟨1, by omega⟩ : ℤ) - (q ⟨0, by omega⟩ : ℤ)).natAbs = 24 := by
        rfl
      exact he0 ▸ hd
    · refine Finset.dvd_gcd fun j _ => ?_
      fin_cases j <;> simp [q]
  have hsN : ∀ N : ℕ, asymptoticLatticeStep q N = Nat.gcd 27 (48 * N) := fun N => by
    rw [(asymptoticLatticeStep_eq_gcd (by omega) hpos N).1, hL, he,
      show 2 * N * 24 = 48 * N by ring]
  have hall2 : ∀ N : ℕ, 2 ≤ N →
      2 ≤ (scaledDTVSupport q N).card ∧
        actualLatticeStep q N = asymptoticLatticeStep q N := by
    intro N hN2
    by_cases hN3 : 3 ≤ N
    · obtain ⟨hcard, heq, _⟩ := actualLatticeStep_eq_three hpos hN3
      refine ⟨hcard, ?_⟩
      rw [heq, closedFormStepThree, hL]
      have hq0 : q 0 = 1 := by simp [q]
      have hq1 : q 1 = 25 := by simp [q]
      have hq2 : q 2 = 1 := by simp [q]
      rw [hq0, hq1, hq2, min_self, max_self]
      split_ifs with hA hB
      · have h3eq : 3 * Nat.gcd 27 (4 * N) = Nat.gcd 27 (48 * N) := by
          have hnot9 : N % 9 ≠ 0 := by omega
          have hcop16 : Nat.Coprime 16 9 := by norm_num
          have hcop4 : Nat.Coprime 4 27 := by norm_num
          rw [show (27 : ℕ) = 3 * 9 by rfl, show 48 * N = 3 * (16 * N) by ring,
            Nat.gcd_mul_left, Nat.gcd_comm 9, hcop16.gcd_mul_left_cancel N,
            Nat.gcd_comm N 9]
          congr 1
          rw [show 3 * 9 = 27 from rfl, Nat.gcd_comm 27,
            hcop4.gcd_mul_left_cancel N, Nat.gcd_comm N 27]
          have hd27 := Nat.gcd_dvd_left 27 N
          have hdN := Nat.gcd_dvd_right 27 N
          have hnot : ¬ 9 ∣ Nat.gcd 27 N :=
            fun h => hnot9 (Nat.mod_eq_zero_of_dvd (dvd_trans h hdN))
          have hd3 : Nat.gcd 27 N ∣ 3 := by
            have h13 : Nat.gcd 27 N = 1 ∨ Nat.gcd 27 N = 3 := by
              rcases hd27 with ⟨k, hk⟩
              set d := Nat.gcd 27 N
              by_cases hd3' : d ≤ 3
              · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
                rcases this with h0 | h1 | h2 | h3
                · rw [h0, zero_mul] at hk; omega
                · exact Or.inl h1
                · rw [h2] at hk; omega
                · exact Or.inr h3
              · exfalso
                have hk6 : k ≤ 6 := by nlinarith
                rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega)
                  with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · exact hnot ⟨3, by omega⟩
                · omega
                · exact hnot ⟨1, by omega⟩
                · omega
                · omega
                · omega
            rcases h13 with h1 | h3
            · rw [h1]; exact one_dvd 3
            · rw [h3]
          exact Nat.dvd_antisymm
            (Nat.dvd_gcd (dvd_trans hd3 (by norm_num)) hdN)
            (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left 9 N) (by norm_num))
              (Nat.gcd_dvd_right 9 N))
        rw [hsN, show 2 * N * (1 + 1) = 4 * N by ring, h3eq]
      · exfalso; omega
      · rfl
    · have hN2eq : N = 2 := by omega
      subst hN2eq
      have hs2 : asymptoticLatticeStep q 2 = 3 := by rw [hsN]; norm_num
      have hd3 : 3 ∣ actualLatticeStep q 2 := by
        have h := asymptoticLatticeStep_dvd_actualLatticeStep (by omega) q 2
        rwa [hs2] at h
      have hV020 : scaledDTV q 2 (vec3 0 2 0) = 12 := by
        have h := scaledDTV_three_cast q 2 (vec3 0 2 0)
        rw [hL] at h; dsimp [q, vec3] at h; norm_num at h; exact_mod_cast h
      have hV110 : scaledDTV q 2 (vec3 1 1 0) = 69 := by
        have h := scaledDTV_three_cast q 2 (vec3 1 1 0)
        rw [hL] at h; dsimp [q, vec3] at h; norm_num at h; exact_mod_cast h
      have hV200 : scaledDTV q 2 (vec3 2 0 0) = 150 := by
        have h := scaledDTV_three_cast q 2 (vec3 2 0 0)
        rw [hL] at h; dsimp [q, vec3] at h; norm_num at h; exact_mod_cast h
      have hd57 : actualLatticeStep q 2 ∣ 57 := by
        have := actualLatticeStep_dvd_sub q 2 (sum_vec3 1 1 0) (sum_vec3 0 2 0)
        rw [hV110, hV020] at this
        exact Int.natCast_dvd_natCast.mp (by simpa using this)
      have hd81 : actualLatticeStep q 2 ∣ 81 := by
        have := actualLatticeStep_dvd_sub q 2 (sum_vec3 2 0 0) (sum_vec3 1 1 0)
        rw [hV200, hV110] at this
        exact Int.natCast_dvd_natCast.mp (by simpa using this)
      have hH2 : actualLatticeStep q 2 = 3 := by
        have hg : actualLatticeStep q 2 ∣ Nat.gcd 57 81 := Nat.dvd_gcd hd57 hd81
        have h5781 : Nat.gcd 57 81 = 3 := by norm_num
        rw [h5781] at hg
        exact Nat.dvd_antisymm hg hd3
      exact ⟨(actualLatticeStep_pos_iff q 2).mp (by omega), hH2.trans hs2.symm⟩
  have hsp := onsetThreshold_spec (n := 3) le_rfl hprim
  have hle2 : onsetThreshold q ≤ 2 := hsp.2.2.1 2 (by omega) hall2
  have hge2 : 2 ≤ onsetThreshold q := by
    by_contra hlt
    have heq1 := (hsp.2.1 1 (by omega)).2
    have hs1 : asymptoticLatticeStep q 1 = 3 := by rw [hsN]; norm_num
    have hd69 : 69 ∣ actualLatticeStep q 1 := by
      refine dvd_actualLatticeStep_of_modEq q 1 69 6 ?_
      intro x hx
      have := (Fin.sum_univ_three x).symm.trans hx
      have hval := scaledDTV_three_cast q 1 x
      rw [hL] at hval
      change (scaledDTV q 1 x : ℤ) =
        |(27 : ℤ) * ((x 1 : ℤ) - (x 0 : ℤ)) - 1 * ((25 : ℤ) - 1)| +
          |(27 : ℤ) * ((x 2 : ℤ) - (x 1 : ℤ)) - 1 * ((1 : ℤ) - 25)| at hval
      have h6or75 : scaledDTV q 1 x = 6 ∨ scaledDTV q 1 x = 75 := by
        rcases (show (x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0) ∨ (x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0) ∨
            (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 1) by omega) with
          ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
          (rw [h0, h1, h2] at hval; norm_num at hval; omega)
      rcases h6or75 with h | h <;> rw [h] <;> omega
    have hpos1 : 0 < actualLatticeStep q 1 := by omega
    have := Nat.le_of_dvd hpos1 hd69
    omega
  exact ⟨by omega, fun N hN2 => (hall2 N hN2).2⟩

/-- Sharp boundary phenomena supplementing Section 3 (p. 11) and Section 6, Problem 1 (p. 21):
(1) for `q = (1, 8, 1)` at `N = 3`, `s = 2` and `H = 6` with exact support `{12, 18, 42, 72}`;
(2) for `q = (1, 13, 1, 1)` at `N = 3`, `s = 8` and `H = 16`, while `H = s` for all `N >= 4`;
(3) for `q = (1, 1, 12, 1, 1)` at `N = 3`, `s = 2` and `H = 4`, while `H = s` for all `N >= 4`;
(4) for `q = (1, 2, 1)`, the support is `{6}` at `N = 1`, `{4, 12}` with `s = 4 < 8 = H` and
    `N * min_i r_i = 1 / 2 > 1 / 3` at `N = 2` (showing `N >= 3` is indispensable for `c_* = 1/3`),
    and `N_*(1, 2, 1) = 3`;
(5) for `q = (1, 25, 1)`, two-sided interior dominance holds for all `3 <= N <= 8`, yet
    `H(q, N) = s(q, N)` for every `N >= 2` and `N_*(1, 25, 1) = 2` (compared with `N_0 = 270`). -/
theorem boundary_and_coincidence_examples :
    (scaledDTVSupport (fun i : Fin 3 => if i.1 = 1 then 8 else 1) 3 = {12, 18, 42, 72} ∧
      asymptoticLatticeStep (fun i : Fin 3 => if i.1 = 1 then 8 else 1) 3 = 2 ∧
      actualLatticeStep (fun i : Fin 3 => if i.1 = 1 then 8 else 1) 3 = 6) ∧
    (asymptoticLatticeStep (fun i : Fin 4 => if i.1 = 1 then 13 else 1) 3 = 8 ∧
      actualLatticeStep (fun i : Fin 4 => if i.1 = 1 then 13 else 1) 3 = 16 ∧
      onsetThreshold (fun i : Fin 4 => if i.1 = 1 then 13 else 1) = 4) ∧
    (asymptoticLatticeStep (fun i : Fin 5 => if i.1 = 2 then 12 else 1) 3 = 2 ∧
      actualLatticeStep (fun i : Fin 5 => if i.1 = 2 then 12 else 1) 3 = 4 ∧
      onsetThreshold (fun i : Fin 5 => if i.1 = 2 then 12 else 1) = 4) ∧
    (scaledDTVSupport (fun i : Fin 3 => if i.1 = 1 then 2 else 1) 1 = {6} ∧
      scaledDTVSupport (fun i : Fin 3 => if i.1 = 1 then 2 else 1) 2 = {4, 12} ∧
      asymptoticLatticeStep (fun i : Fin 3 => if i.1 = 1 then 2 else 1) 2 = 4 ∧
      actualLatticeStep (fun i : Fin 3 => if i.1 = 1 then 2 else 1) 2 = 8 ∧
      onsetThreshold (fun i : Fin 3 => if i.1 = 1 then 2 else 1) = 3) ∧
    (onsetThreshold (fun i : Fin 3 => if i.1 = 1 then 25 else 1) = 2 ∧
      ∀ N : ℕ, 2 ≤ N →
        actualLatticeStep (fun i : Fin 3 => if i.1 = 1 then 25 else 1) N =
          asymptoticLatticeStep (fun i : Fin 3 => if i.1 = 1 then 25 else 1) N) := by
  have h181 : scaledDTVSupport (fun i : Fin 3 => if i.1 = 1 then 8 else 1) 3 = {12, 18, 42, 72} ∧
      asymptoticLatticeStep (fun i : Fin 3 => if i.1 = 1 then 8 else 1) 3 = 2 ∧
      actualLatticeStep (fun i : Fin 3 => if i.1 = 1 then 8 else 1) 3 = 6 := by
    have hfam := banic_elezovic_family_three (N := 3) le_rfl
    have hs : asymptoticLatticeStep (fun i : Fin 3 => if i.1 = 1 then 8 else 1) 3 = 2 := hfam.2.2.1
    have hH : actualLatticeStep (fun i : Fin 3 => if i.1 = 1 then 8 else 1) 3 = 6 := hfam.2.2.2.1
    have hL : profileSum (fun i : Fin 3 => if i.1 = 1 then 8 else 1) = 10 := hfam.2.1
    refine ⟨?_, hs, hH⟩
    ext v
    simp only [scaledDTVSupport, Finset.mem_image, mem_histogramSimplex_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hsum : x 0 + x 1 + x 2 = 3 := (Fin.sum_univ_three x).symm.trans hx
      have hval := scaledDTV_three_cast (fun i : Fin 3 => if i.1 = 1 then 8 else 1) 3 x
      rw [hL] at hval
      simp only [show (if (0 : Fin 3).1 = 1 then (8 : ℕ) else 1) = 1 from rfl,
        show (if (1 : Fin 3).1 = 1 then (8 : ℕ) else 1) = 8 from rfl,
        show (if (2 : Fin 3).1 = 1 then (8 : ℕ) else 1) = 1 from rfl] at hval
      push_cast at hval
      rcases (show x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2 ∨ x 1 = 3 by omega) with h1 | h1 | h1 | h1
      · have h02 : (x 0 = 0 ∧ x 2 = 3) ∨ (x 0 = 1 ∧ x 2 = 2) ∨
            (x 0 = 2 ∧ x 2 = 1) ∨ (x 0 = 3 ∧ x 2 = 0) := by omega
        rcases h02 with ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ <;>
          (rw [h0, h1, h2] at hval; norm_num at hval; omega)
      · have h02 : (x 0 = 0 ∧ x 2 = 2) ∨ (x 0 = 1 ∧ x 2 = 1) ∨ (x 0 = 2 ∧ x 2 = 0) := by omega
        rcases h02 with ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ <;>
          (rw [h0, h1, h2] at hval; norm_num at hval; omega)
      · have h02 : (x 0 = 0 ∧ x 2 = 1) ∨ (x 0 = 1 ∧ x 2 = 0) := by omega
        rcases h02 with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;>
          (rw [h0, h1, h2] at hval; norm_num at hval; omega)
      · have h0 : x 0 = 0 := by omega
        have h2 : x 2 = 0 := by omega
        rw [h0, h1, h2] at hval; norm_num at hval; omega
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨vec3 1 2 0, sum_vec3 1 2 0, ?_⟩
        have hv := scaledDTV_three_cast (fun i : Fin 3 => if i.1 = 1 then 8 else 1) 3 (vec3 1 2 0)
        rw [hL] at hv; dsimp [vec3] at hv; norm_num at hv; exact_mod_cast hv
      · refine ⟨vec3 0 3 0, sum_vec3 0 3 0, ?_⟩
        have hv := scaledDTV_three_cast (fun i : Fin 3 => if i.1 = 1 then 8 else 1) 3 (vec3 0 3 0)
        rw [hL] at hv; dsimp [vec3] at hv; norm_num at hv; exact_mod_cast hv
      · refine ⟨vec3 2 1 0, sum_vec3 2 1 0, ?_⟩
        have hv := scaledDTV_three_cast (fun i : Fin 3 => if i.1 = 1 then 8 else 1) 3 (vec3 2 1 0)
        rw [hL] at hv; dsimp [vec3] at hv; norm_num at hv; exact_mod_cast hv
      · refine ⟨vec3 3 0 0, sum_vec3 3 0 0, ?_⟩
        have hv := scaledDTV_three_cast (fun i : Fin 3 => if i.1 = 1 then 8 else 1) 3 (vec3 3 0 0)
        rw [hL] at hv; dsimp [vec3] at hv; norm_num at hv; exact_mod_cast hv
  have h13 : asymptoticLatticeStep (fun i : Fin 4 => if i.1 = 1 then 13 else 1) 3 = 8 ∧
      actualLatticeStep (fun i : Fin 4 => if i.1 = 1 then 13 else 1) 3 = 16 ∧
      onsetThreshold (fun i : Fin 4 => if i.1 = 1 then 13 else 1) = 4 := by
    set q4 : Fin 4 → ℕ := fun i => if i.1 = 1 then 13 else 1
    have hhd := high_dim_sharpness_family (n := 4) (e := 2) (u := 1) (N := 3)
      le_rfl rfl rfl le_rfl rfl
    have hprim : IsPrimitivePosProfile q4 := hhd.1
    have hL : profileSum q4 = 16 := hhd.2.1
    have he : edgeDiffGcd q4 = 12 := by
      refine Nat.dvd_antisymm ?_ ?_
      · have hd := Finset.gcd_dvd (f := fun j : Fin (4 - 1) =>
          ((q4 ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
            (q4 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le 4 1)⟩ : ℤ)).natAbs)
          (Finset.mem_univ ⟨0, by omega⟩)
        have he0 : ((q4 ⟨1, by omega⟩ : ℤ) - (q4 ⟨0, by omega⟩ : ℤ)).natAbs = 12 := by
          rfl
        exact he0 ▸ hd
      · refine Finset.dvd_gcd fun j _ => ?_
        fin_cases j <;> simp [q4]
    have hs : asymptoticLatticeStep q4 3 = 8 := by
      rw [(asymptoticLatticeStep_eq_gcd (by omega) hprim.1 3).1, hL, he]; norm_num
    have hH : actualLatticeStep q4 3 = 16 := by
      have h2 := hhd.2.2.2.1
      change actualLatticeStep q4 3 = 2 * asymptoticLatticeStep q4 3 at h2
      omega
    have hsp := onsetThreshold_spec (n := 4) (by omega) hprim
    have hle4 : onsetThreshold q4 ≤ 4 := by
      have := hsp.2.2.2.2 1 Nat.one_pos hhd.2.2.1
      rw [hL] at this
      exact le_trans this (by omega)
    have hge4 : 4 ≤ onsetThreshold q4 := by
      by_contra hlt
      have := (hsp.2.1 3 (by omega)).2
      omega
    exact ⟨hs, hH, by omega⟩
  have h12 : asymptoticLatticeStep (fun i : Fin 5 => if i.1 = 2 then 12 else 1) 3 = 2 ∧
      actualLatticeStep (fun i : Fin 5 => if i.1 = 2 then 12 else 1) 3 = 4 ∧
      onsetThreshold (fun i : Fin 5 => if i.1 = 2 then 12 else 1) = 4 := by
    set q5 : Fin 5 → ℕ := fun i => if i.1 = 2 then 12 else 1
    have hpos : ∀ i : Fin 5, 0 < q5 i := by intro i; dsimp [q5]; split_ifs <;> omega
    have hprim : IsPrimitivePosProfile q5 := by
      refine ⟨hpos, Nat.dvd_one.mp ?_⟩
      simpa [q5] using Finset.gcd_dvd (f := q5) (Finset.mem_univ (0 : Fin 5))
    have hL : profileSum q5 = 16 := by
      change (Finset.univ : Finset (Fin 5)).sum q5 = 16
      simp [Fin.sum_univ_succ, q5]
    have he : edgeDiffGcd q5 = 11 := by
      refine Nat.dvd_antisymm ?_ ?_
      · have hd := Finset.gcd_dvd (f := fun j : Fin (5 - 1) =>
          ((q5 ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
            (q5 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le 5 1)⟩ : ℤ)).natAbs)
          (Finset.mem_univ ⟨1, by omega⟩)
        have he1 : ((q5 ⟨2, by omega⟩ : ℤ) - (q5 ⟨1, by omega⟩ : ℤ)).natAbs = 11 := by
          rfl
        exact he1 ▸ hd
      · refine Finset.dvd_gcd fun j _ => ?_
        fin_cases j <;> simp [q5]
    have hs : asymptoticLatticeStep q5 3 = 2 := by
      rw [(asymptoticLatticeStep_eq_gcd (by omega) hpos 3).1, hL, he]; norm_num
    have hsp2 : IsInteriorSpike q5 3 ⟨2, by omega⟩ := by
      refine ⟨by dsimp; omega, by dsimp; omega, ?_, ?_⟩ <;> simp [hL, q5]
    have hdj : collapsedEdgeDiffGcd q5 ⟨2, by omega⟩ = 22 := by
      dsimp [collapsedEdgeDiffGcd]
      have hsec : (((Finset.univ : Finset (Fin 4)).filter
          fun i => i.1 + 1 ≠ 2 ∧ i.1 ≠ 2).gcd fun i =>
            ((q5 ⟨i.1 + 1, by omega⟩ : ℤ) - (q5 ⟨i.1, by omega⟩ : ℤ)).natAbs) = 0 := by
        rw [Finset.gcd_eq_zero_iff]
        intro i hi
        fin_cases i <;> simp_all [q5]
      rw [hsec]
      simp [q5]
    have hH : actualLatticeStep q5 3 = 4 := by
      rw [(actualLatticeStep_eq_of_four_le (by omega) hpos (by omega)).2.2.2.1 ⟨2, by omega⟩ hsp2,
        hL, hdj]
      norm_num
    have hsp := onsetThreshold_spec (n := 5) (by omega) hprim
    have hle4 : onsetThreshold q5 ≤ 4 := by
      refine hsp.2.2.1 4 (by omega) fun N hN4 => ?_
      have hall := actualLatticeStep_eq_of_four_le (by omega) hpos (show 3 ≤ N by omega)
      refine ⟨hall.1, hall.2.2.2.2 fun j hj => ?_⟩
      rcases hj with ⟨hj0, hj1, hl, _⟩
      rw [hL] at hl
      fin_cases j <;> (simp_all [q5]; try omega)
    have hge4 : 4 ≤ onsetThreshold q5 := by
      by_contra hlt
      have := (hsp.2.1 3 (by omega)).2
      omega
    exact ⟨hs, hH, by omega⟩
  have h121 : scaledDTVSupport (fun i : Fin 3 => if i.1 = 1 then 2 else 1) 1 = {6} ∧
      scaledDTVSupport (fun i : Fin 3 => if i.1 = 1 then 2 else 1) 2 = {4, 12} ∧
      asymptoticLatticeStep (fun i : Fin 3 => if i.1 = 1 then 2 else 1) 2 = 4 ∧
      actualLatticeStep (fun i : Fin 3 => if i.1 = 1 then 2 else 1) 2 = 8 ∧
      onsetThreshold (fun i : Fin 3 => if i.1 = 1 then 2 else 1) = 3 := by
    set q := (fun i : Fin 3 => if i.1 = 1 then 2 else 1)
    have hpos : ∀ i : Fin 3, 0 < q i := by intro i; fin_cases i <;> dsimp [q, vec3] <;> omega
    have hprim : IsPrimitivePosProfile q := by
      refine ⟨hpos, Nat.dvd_one.mp ?_⟩
      simpa [q, vec3] using Finset.gcd_dvd (f := q) (Finset.mem_univ (0 : Fin 3))
    have hL : profileSum q = 4 := by rw [profileSum_three]; rfl
    have hsupp1 : scaledDTVSupport q 1 = {6} := by
      ext v
      simp only [scaledDTVSupport, Finset.mem_image, mem_histogramSimplex_iff,
        Finset.mem_singleton]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have := (Fin.sum_univ_three x).symm.trans hx
        have hval := scaledDTV_three_cast q 1 x
        rw [hL] at hval
        simp only [q, show (0 : Fin 3).1 = 0 from rfl, show (1 : Fin 3).1 = 1 from rfl,
          show (2 : Fin 3).1 = 2 from rfl, ↓reduceIte] at hval
        rcases (show (x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0) ∨ (x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0) ∨
            (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 1) by omega) with
          ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
          (rw [h0, h1, h2] at hval; norm_num at hval; exact_mod_cast hval)
      · rintro rfl
        refine ⟨vec3 1 0 0, sum_vec3 1 0 0, ?_⟩
        have hval := scaledDTV_three_cast q 1 (vec3 1 0 0)
        rw [hL] at hval; dsimp [q, vec3] at hval; norm_num at hval; exact_mod_cast hval
    have hsupp2 : scaledDTVSupport q 2 = {4, 12} := by
      ext v
      simp only [scaledDTVSupport, Finset.mem_image, mem_histogramSimplex_iff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have := (Fin.sum_univ_three x).symm.trans hx
        have hval := scaledDTV_three_cast q 2 x
        rw [hL] at hval
        have hq0 : q 0 = 1 := rfl
        have hq1 : q 1 = 2 := rfl
        have hq2 : q 2 = 1 := rfl
        rw [hq0, hq1, hq2] at hval
        push_cast at hval
        rcases (show (x 0 = 2 ∧ x 1 = 0 ∧ x 2 = 0) ∨ (x 0 = 0 ∧ x 1 = 2 ∧ x 2 = 0) ∨
            (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 2) ∨ (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 0) ∨
            (x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 1) ∨ (x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 1) by omega) with
          ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
          ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
          (rw [h0, h1, h2] at hval; norm_num at hval; omega)
      · rintro (rfl | rfl)
        · refine ⟨vec3 1 1 0, sum_vec3 1 1 0, ?_⟩
          have hval := scaledDTV_three_cast q 2 (vec3 1 1 0)
          rw [hL] at hval; dsimp [q, vec3] at hval; norm_num at hval; exact_mod_cast hval
        · refine ⟨vec3 2 0 0, sum_vec3 2 0 0, ?_⟩
          have hval := scaledDTV_three_cast q 2 (vec3 2 0 0)
          rw [hL] at hval; dsimp [q, vec3] at hval; norm_num at hval; exact_mod_cast hval
    have he : edgeDiffGcd q = 1 := by
      refine Nat.dvd_one.mp ?_
      have hd := Finset.gcd_dvd (f := fun j : Fin (3 - 1) =>
        ((q ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
          (q ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le 3 1)⟩ : ℤ)).natAbs)
        (Finset.mem_univ ⟨0, by omega⟩)
      have he0 : ((q ⟨1, by omega⟩ : ℤ) - (q ⟨0, by omega⟩ : ℤ)).natAbs = 1 := by
        rfl
      exact he0 ▸ hd
    have hs2 : asymptoticLatticeStep q 2 = 4 := by
      rw [(asymptoticLatticeStep_eq_gcd (by omega) hpos 2).1, hL, he]; norm_num
    have hH2 : actualLatticeStep q 2 = 8 := by
      dsimp only [actualLatticeStep]
      rw [hsupp2]
      simp
    have hsp := onsetThreshold_spec (n := 3) le_rfl hprim
    have hle3 : onsetThreshold q ≤ 3 := by
      have := hsp.2.2.2.2 1 Nat.one_pos hpos
      rw [hL] at this
      exact le_trans this (by omega)
    have hge3 : 3 ≤ onsetThreshold q := by
      by_contra hlt
      have := (hsp.2.1 2 (by omega)).2
      omega
    exact ⟨hsupp1, hsupp2, hs2, hH2, by omega⟩
  exact ⟨h181, h13, h12, h121, example_coincidence_three⟩

/-- Affirmative resolution of Banic and Elezovic (arXiv:2611.41657v1, Section 6, Problem 1,
p. 21): there exists an absolute constant `c > 0` (sharply `c = 1 / 3`) such that for every
`n >= 3`, every primitive positive integer profile `q : Fin n -> Nat`, and every sample size
`N >= 3`, if `N * min_i r_i >= c` (where `r_i = q_i / L`), then the support of the scaled centered
discrete total variation `V` has at least two elements and its actual lattice step `H` equals the
asymptotic step `s` of Theorem 3.1(c). -/
theorem main :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 3 ≤ n →
        ∀ (q : Fin n → ℕ), IsPrimitivePosProfile q →
          ∀ (N : ℕ), 3 ≤ N →
            (∀ i : Fin n, c ≤ (N : ℝ) * ((q i : ℝ) / (profileSum q : ℝ))) →
            2 ≤ (scaledDTVSupport q N).card ∧
              actualLatticeStep q N = asymptoticLatticeStep q N :=
  ⟨(1 : ℝ) / 3, by norm_num, fun _ hn _ hq _ hN hbound =>
    actualLatticeStep_eq_of_one_third_le hn hq hN hbound⟩

end Arxiv261141657

end
