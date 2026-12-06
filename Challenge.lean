module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice.Nat

@[expose] public section
namespace Arxiv261141657
def IsPrimitivePosProfile {n : ℕ} (q : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, 0 < q i) ∧ Finset.univ.gcd q = 1
def profileSum {n : ℕ} (q : Fin n → ℕ) : ℕ :=
  Finset.univ.sum q
def edgeDiffGcd {n : ℕ} (q : Fin n → ℕ) : ℕ :=
  (Finset.univ : Finset (Fin (n - 1))).gcd fun j =>
    ((q ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
      (q ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : ℤ)).natAbs
def latticeBaseGcd {n : ℕ} (q : Fin n → ℕ) (N : ℕ) : ℕ :=
  Nat.gcd (profileSum q) (N * edgeDiffGcd q)
def asymptoticLatticeStep {n : ℕ} (q : Fin n → ℕ) (N : ℕ) : ℕ :=
  if (profileSum q / latticeBaseGcd q N) % 2 = 1 then
    latticeBaseGcd q N
  else
    2 * latticeBaseGcd q N
def histogramSimplex (n N : ℕ) : Finset (Fin n → ℕ) :=
  (((Finset.univ : Finset (Fin n → Fin (N + 1))).image fun f i => (f i).1).filter
    fun x => Finset.univ.sum x = N)
def scaledDTV {n : ℕ} (q : Fin n → ℕ) (N : ℕ) (x : Fin n → ℕ) : ℕ :=
  (Finset.univ : Finset (Fin (n - 1))).sum fun j =>
    ((profileSum q : ℤ) *
        ((x ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
          (x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : ℤ)) -
      (N : ℤ) *
        ((q ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : ℤ) -
          (q ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : ℤ))).natAbs
def scaledDTVSupport {n : ℕ} (q : Fin n → ℕ) (N : ℕ) : Finset ℕ :=
  (histogramSimplex n N).image (scaledDTV q N)
def actualLatticeStep {n : ℕ} (q : Fin n → ℕ) (N : ℕ) : ℕ :=
  (scaledDTVSupport q N).gcd fun u =>
    (scaledDTVSupport q N).gcd fun v => ((u : ℤ) - (v : ℤ)).natAbs
def IsInteriorSpike {n : ℕ} (q : Fin n → ℕ) (N : ℕ) (j : Fin n) : Prop :=
  0 < j.1 ∧
    ∃ h : j.1 + 1 < n,
      (N - 1) * profileSum q + N * q ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩ <
          N * q j ∧
        (N - 1) * profileSum q + N * q ⟨j.1 + 1, h⟩ < N * q j
def collapsedEdgeDiffGcd {n : ℕ} (q : Fin n → ℕ) (j : Fin n) : ℕ :=
  Nat.gcd
    ((2 * (q j : ℤ) -
        (q ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩ : ℤ) -
        (q ⟨(j.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2)⟩ : ℤ)).natAbs)
    (((Finset.univ : Finset (Fin (n - 1))).filter fun i => i.1 + 1 ≠ j.1 ∧ i.1 ≠ j.1).gcd
      fun i =>
        ((q ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ : ℤ) -
          (q ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ : ℤ)).natAbs)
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
noncomputable def onsetThreshold {n : ℕ} (q : Fin n → ℕ) : ℕ :=
  sInf {M : ℕ | 1 ≤ M ∧
    ∀ N : ℕ, M ≤ N →
      2 ≤ (scaledDTVSupport q N).card ∧ actualLatticeStep q N = asymptoticLatticeStep q N}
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
                  (profileSum q : ℝ))| := by sorry
theorem asymptoticLatticeStep_eq_gcd {n : ℕ} (hn : 1 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ i : Fin n, 0 < q i) (N : ℕ) :
    asymptoticLatticeStep q N = Nat.gcd (profileSum q) (2 * N * edgeDiffGcd q) ∧
      0 < asymptoticLatticeStep q N := by sorry
theorem asymptoticLatticeStep_dvd_actualLatticeStep {n : ℕ} (hn : 1 ≤ n) (q : Fin n → ℕ)
    (N : ℕ) :
    asymptoticLatticeStep q N ∣ actualLatticeStep q N := by sorry
theorem actualLatticeStep_eq_three {q : Fin 3 → ℕ} (hq : ∀ i : Fin 3, 0 < q i)
    {N : ℕ} (hN : 3 ≤ N) :
    2 ≤ (scaledDTVSupport q N).card ∧
      actualLatticeStep q N = closedFormStepThree q N ∧
      (((N - 1) * profileSum q + N * min (q 0) (q 2) < N * q 1 ∧
          (N - 2) * profileSum q + N * max (q 0) (q 2) < N * q 1 ∧
          N * q 1 ≤ (N - 1) * profileSum q + N * max (q 0) (q 2)) →
        actualLatticeStep q N = asymptoticLatticeStep q N ∨
          actualLatticeStep q N = 3 * asymptoticLatticeStep q N) := by sorry
theorem actualLatticeStep_eq_of_four_le {n : ℕ} (hn : 4 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ i : Fin n, 0 < q i) {N : ℕ} (hN : 3 ≤ N) :
    2 ≤ (scaledDTVSupport q N).card ∧
      actualLatticeStep q N ∣ profileSum q ∧
      (∀ j₁ j₂ : Fin n, IsInteriorSpike q N j₁ → IsInteriorSpike q N j₂ → j₁ = j₂) ∧
      (∀ j : Fin n, IsInteriorSpike q N j →
        actualLatticeStep q N = Nat.gcd (profileSum q) (2 * N * collapsedEdgeDiffGcd q j)) ∧
      ((∀ j : Fin n, ¬ IsInteriorSpike q N j) →
        actualLatticeStep q N = asymptoticLatticeStep q N) := by sorry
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
          2 * ((N - 1) * profileSum q + N * max (q 0) (q 2) - N * q 1)) := by sorry
theorem isExceptionalPair_iff_of_four_le {n : ℕ} (hn : 4 ≤ n) {q : Fin n → ℕ}
    (hq : ∀ i : Fin n, 0 < q i) {N : ℕ} (hN : 3 ≤ N) :
    asymptoticLatticeStep q N < actualLatticeStep q N ↔
      ∃ j : Fin n, IsInteriorSpike q N j ∧
        Nat.gcd (profileSum q) (2 * N * edgeDiffGcd q) <
          Nat.gcd (profileSum q) (2 * N * collapsedEdgeDiffGcd q j) := by sorry
theorem actualLatticeStep_eq_of_inv_dim_le {n : ℕ} (hn : 3 ≤ n) {q : Fin n → ℕ}
    (hq : IsPrimitivePosProfile q) {N : ℕ} (hN : 3 ≤ N)
    (hbound : ∀ i : Fin n, (1 : ℝ) / (n : ℝ) ≤ (N : ℝ) * ((q i : ℝ) / (profileSum q : ℝ))) :
    2 ≤ (scaledDTVSupport q N).card ∧
      actualLatticeStep q N = asymptoticLatticeStep q N := by sorry
theorem banic_elezovic_family_three {N : ℕ} (hN : 3 ≤ N) :
    let q : Fin 3 → ℕ := fun i => if i.1 = 1 then 3 * N - 1 else 1
    IsPrimitivePosProfile q ∧
      profileSum q = 3 * N + 1 ∧
      asymptoticLatticeStep q N = Nat.gcd 2 (N + 1) ∧
      actualLatticeStep q N = 3 * Nat.gcd 4 (N - 1) ∧
      asymptoticLatticeStep q N < actualLatticeStep q N := by sorry
theorem exists_exceptional_gt_of_lt_inv_dim (n : ℕ) (hn : 3 ≤ n) (c : ℝ)
    (hc : c < (1 : ℝ) / (n : ℝ)) (Nmin : ℕ) :
    ∃ (N : ℕ) (q : Fin n → ℕ),
      max 3 Nmin ≤ N ∧
        IsPrimitivePosProfile q ∧
        (∀ i : Fin n, c < (N : ℝ) * ((q i : ℝ) / (profileSum q : ℝ))) ∧
        asymptoticLatticeStep q N < actualLatticeStep q N := by sorry
theorem actualLatticeStep_eq_of_one_third_le {n : ℕ} (hn : 3 ≤ n) {q : Fin n → ℕ}
    (hq : IsPrimitivePosProfile q) {N : ℕ} (hN : 3 ≤ N)
    (hbound : ∀ i : Fin n, (1 : ℝ) / 3 ≤ (N : ℝ) * ((q i : ℝ) / (profileSum q : ℝ))) :
    2 ≤ (scaledDTVSupport q N).card ∧
      actualLatticeStep q N = asymptoticLatticeStep q N := by sorry
theorem not_universal_of_lt_one_third (c : ℝ) (hc : c < (1 : ℝ) / 3) :
    ¬ ∀ (n : ℕ), 3 ≤ n →
        ∀ (q : Fin n → ℕ), IsPrimitivePosProfile q →
          ∀ (N : ℕ), 3 ≤ N →
            (∀ i : Fin n, c ≤ (N : ℝ) * ((q i : ℝ) / (profileSum q : ℝ))) →
            actualLatticeStep q N = asymptoticLatticeStep q N := by sorry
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
        onsetThreshold q ≤ max 3 ((profileSum q + n * m - 1) / (n * m))) := by sorry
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
          asymptoticLatticeStep (fun i : Fin 3 => if i.1 = 1 then 25 else 1) N) := by sorry
theorem main :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 3 ≤ n →
        ∀ (q : Fin n → ℕ), IsPrimitivePosProfile q →
          ∀ (N : ℕ), 3 ≤ N →
            (∀ i : Fin n, c ≤ (N : ℝ) * ((q i : ℝ) / (profileSum q : ℝ))) →
            2 ≤ (scaledDTVSupport q N).card ∧
              actualLatticeStep q N = asymptoticLatticeStep q N := by sorry
end Arxiv261141657

end
