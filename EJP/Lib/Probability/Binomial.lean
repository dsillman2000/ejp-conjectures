module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators

public section

namespace EJP.Lib.Probability

/-!
# Finite binomial tails (generic library layer)

Elementary facts about the binomial distribution on $\{0,\dots,n\}$, proved
with the binomial theorem and finite sums only. The lower-tail bound is a
finite Chebyshev inequality used to control deletion counts in the voter model.
-/

/-- The binomial mass at $k$. -/
@[expose] noncomputable def binomProb (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- The binomial masses sum to one. -/
theorem sum_binomProb (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n + 1), binomProb n p k) = 1 := by
  unfold binomProb
  calc
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)
        = ∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (Nat.choose n k : ℝ) := by
            apply Finset.sum_congr rfl
            intro k hk
            ring
    _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
    _ = 1 := by ring

/-- $\sum k\,\mathbb P(k)=np$. -/
theorem binom_mean (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) * binomProb n p k) = (n : ℝ) * p := by
  unfold binomProb
  cases n with
  | zero => simp
  | succ n =>
      have hchoose : ∀ x : ℕ, (x + 1) * Nat.choose (n + 1) (x + 1) =
          (n + 1) * Nat.choose n x := by
        intro x
        simpa [Nat.mul_comm, Nat.add_comm, Nat.add_assoc] using (Nat.add_one_mul_choose_eq n x).symm
      have hsum : (∑ x ∈ Finset.range (n + 1),
          ((x + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (x + 1) : ℝ) *
            p ^ (x + 1) * (1 - p) ^ (n - x)) =
          (n + 1 : ℝ) * p := by
        calc
          (∑ x ∈ Finset.range (n + 1),
              ((x + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (x + 1) : ℝ) *
                p ^ (x + 1) * (1 - p) ^ (n - x))
              = ∑ x ∈ Finset.range (n + 1), p *
                  (((x + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (x + 1) : ℝ) *
                    p ^ x * (1 - p) ^ (n - x)) := by
                    apply Finset.sum_congr rfl
                    intro x hx
                    rw [pow_succ']
                    ring
          _ = ∑ x ∈ Finset.range (n + 1), p *
                  (((n + 1 : ℕ) : ℝ) * (Nat.choose n x : ℝ) *
                    p ^ x * (1 - p) ^ (n - x)) := by
                    apply Finset.sum_congr rfl
                    intro x hx
                    have hc : (((x + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (x + 1) : ℝ)) =
                        (((n + 1 : ℕ) : ℝ) * (Nat.choose n x : ℝ)) := by
                      exact_mod_cast hchoose x
                    rw [hc]
          _ = ∑ x ∈ Finset.range (n + 1), ((n + 1 : ℝ) * p) *
                  ((Nat.choose n x : ℝ) * p ^ x * (1 - p) ^ (n - x)) := by
                    apply Finset.sum_congr rfl
                    intro x hx
                    norm_num
                    ring_nf
          _ = ((n + 1 : ℝ) * p) * (∑ x ∈ Finset.range (n + 1),
                  (Nat.choose n x : ℝ) * p ^ x * (1 - p) ^ (n - x)) := by
                    rw [Finset.mul_sum]
          _ = (n + 1 : ℝ) * p := by
                    have hone : (∑ x ∈ Finset.range (n + 1),
                        (Nat.choose n x : ℝ) * p ^ x * (1 - p) ^ (n - x)) = 1 := by
                      calc
                        (∑ x ∈ Finset.range (n + 1),
                            (Nat.choose n x : ℝ) * p ^ x * (1 - p) ^ (n - x))
                            = ∑ x ∈ Finset.range (n + 1), p ^ x * (1 - p) ^ (n - x) *
                                (Nat.choose n x : ℝ) := by
                                apply Finset.sum_congr rfl
                                intro x hx
                                ring
                        _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
                        _ = 1 := by ring
                    rw [hone]
                    ring
      have hreindex : (∑ k ∈ Finset.range (n + 1 + 1), (k : ℝ) *
          ((Nat.choose (n + 1) k : ℝ) * p ^ k * (1 - p) ^ (n + 1 - k))) =
          ∑ x ∈ Finset.range (n + 1), ((x + 1 : ℕ) : ℝ) *
            (Nat.choose (n + 1) (x + 1) : ℝ) * p ^ (x + 1) * (1 - p) ^ (n - x) := by
        rw [Finset.sum_range_succ']
        simp
        apply Finset.sum_congr rfl
        intro x hx
        ring
      rw [hreindex]
      norm_num at hsum ⊢
      exact hsum

/-- The factorial second moment: $\sum k(k-1)\mathbb P(k)=n(n-1)p^2$. -/
theorem binom_factorial_second_moment (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n + 1), ((k : ℝ) * ((k : ℝ) - 1)) * binomProb n p k) =
      (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
  unfold binomProb
  rcases n with _ | _ | n
  · simp
  · norm_num [Finset.sum_range_succ]
  · -- n = n+2
    have hchoose : ∀ x : ℕ,
        ((x + 2 : ℕ) : ℝ) * (((x + 2 : ℕ) : ℝ) - 1) * (Nat.choose (n + 2) (x + 2) : ℝ) =
          (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) * (Nat.choose n x : ℝ) := by
      intro x
      have h1 : (x + 2) * (x + 1) * Nat.choose (n + 2) (x + 2) =
          (n + 2) * (n + 1) * Nat.choose n x := by
        calc
          (x + 2) * (x + 1) * Nat.choose (n + 2) (x + 2)
              = (x + 1) * ((x + 2) * Nat.choose (n + 2) (x + 2)) := by ring
          _ = (x + 1) * ((n + 2) * Nat.choose (n + 1) (x + 1)) := by
                  congr 1
                  rw [Nat.mul_comm (x + 2)]
                  rw [← Nat.add_one_mul_choose_eq (n + 1) (x + 1)]
          _ = (n + 2) * ((x + 1) * Nat.choose (n + 1) (x + 1)) := by ring
          _ = (n + 2) * ((n + 1) * Nat.choose n x) := by
                  congr 1
                  rw [Nat.mul_comm (x + 1)]
                  rw [← Nat.add_one_mul_choose_eq n x]
          _ = (n + 2) * (n + 1) * Nat.choose n x := by ring
      have h1' : (↑x + 2) * (↑x + 1) * ↑((n + 2).choose (x + 2)) =
          (↑n + 2) * (↑n + 1) * ↑(n.choose x) := by exact_mod_cast h1
      norm_num
      rw [show (↑x : ℝ) + 2 - 1 = ↑x + 1 by ring]
      rw [show (↑n : ℝ) + 2 - 1 = ↑n + 1 by ring]
      exact_mod_cast h1
    have hsum : (∑ x ∈ Finset.range (n + 1),
        (((x + 2 : ℕ) : ℝ) * (((x + 2 : ℕ) : ℝ) - 1)) *
          (Nat.choose (n + 2) (x + 2) : ℝ) * p ^ (x + 2) * (1 - p) ^ (n - x)) =
        ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * p ^ 2 := by
      calc
        (∑ x ∈ Finset.range (n + 1),
            (((x + 2 : ℕ) : ℝ) * (((x + 2 : ℕ) : ℝ) - 1)) *
              (Nat.choose (n + 2) (x + 2) : ℝ) * p ^ (x + 2) * (1 - p) ^ (n - x))
            = ∑ x ∈ Finset.range (n + 1), p ^ 2 *
                ((((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) *
                  (Nat.choose n x : ℝ) * p ^ x * (1 - p) ^ (n - x)) := by
                apply Finset.sum_congr rfl
                intro x hx
                rw [hchoose x]
                rw [pow_add]
                ring
        _ = p ^ 2 * (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) *
              (∑ x ∈ Finset.range (n + 1), (Nat.choose n x : ℝ) * p ^ x * (1 - p) ^ (n - x)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro x hx
                ring
        _ = p ^ 2 * (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) := by
                have hone : (∑ x ∈ Finset.range (n + 1), (Nat.choose n x : ℝ) * p ^ x * (1 - p) ^ (n - x)) = 1 := by
                  calc
                    (∑ x ∈ Finset.range (n + 1), (Nat.choose n x : ℝ) * p ^ x * (1 - p) ^ (n - x))
                        = ∑ x ∈ Finset.range (n + 1), p ^ x * (1 - p) ^ (n - x) * (Nat.choose n x : ℝ) := by
                            apply Finset.sum_congr rfl
                            intro x hx
                            ring
                    _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
                    _ = 1 := by ring
                rw [hone]
                ring
        _ = ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * p ^ 2 := by ring
    have hreindex : (∑ k ∈ Finset.range (n + 2 + 1), ((k : ℝ) * ((k : ℝ) - 1)) *
        ((Nat.choose (n + 2) k : ℝ) * p ^ k * (1 - p) ^ (n + 2 - k))) =
        ∑ x ∈ Finset.range (n + 1), (((x + 2 : ℕ) : ℝ) * (((x + 2 : ℕ) : ℝ) - 1)) *
          (Nat.choose (n + 2) (x + 2) : ℝ) * p ^ (x + 2) * (1 - p) ^ (n - x) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp
      apply Finset.sum_congr rfl
      intro x hx
      ring
    rw [hreindex]
    exact hsum



/-- The variance: $\sum (k-np)^2\mathbb P(k)=np(1-p)$. -/
theorem binom_variance (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n + 1), (((k : ℝ) - (n : ℝ) * p) ^ 2) * binomProb n p k) =
      (n : ℝ) * p * (1 - p) := by
  calc
    (∑ k ∈ Finset.range (n + 1), (((k : ℝ) - (n : ℝ) * p) ^ 2) * binomProb n p k)
        = ∑ k ∈ Finset.range (n + 1),
            (((k : ℝ) * ((k : ℝ) - 1) + (1 - 2 * (n : ℝ) * p) * (k : ℝ) +
              ((n : ℝ) * p) ^ 2) * binomProb n p k) := by
            apply Finset.sum_congr rfl
            intro k hk
            ring
    _ = (∑ k ∈ Finset.range (n + 1), ((k : ℝ) * ((k : ℝ) - 1)) * binomProb n p k) +
          (1 - 2 * (n : ℝ) * p) * (∑ k ∈ Finset.range (n + 1), (k : ℝ) * binomProb n p k) +
          (((n : ℝ) * p) ^ 2) * (∑ k ∈ Finset.range (n + 1), binomProb n p k) := by
            simp_rw [add_mul]
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            have hrew : ∀ k : ℕ, (1 - 2 * (n : ℝ) * p) * (k : ℝ) * binomProb n p k =
                (1 - 2 * (n : ℝ) * p) * ((k : ℝ) * binomProb n p k) := by
              intro k
              ring
            simp_rw [hrew]
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 + (1 - 2 * (n : ℝ) * p) * ((n : ℝ) * p) +
          (((n : ℝ) * p) ^ 2) := by
            rw [binom_factorial_second_moment, binom_mean, sum_binomProb]
            ring
    _ = (n : ℝ) * p * (1 - p) := by ring

/-- Finite Chebyshev bound on the lower tail of the binomial distribution. -/
theorem binom_lower_tail_le (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℕ) (hm : (m : ℝ) < (n : ℝ) * p) :
    (∑ k ∈ Finset.range m, binomProb n p k) ≤
      ((n : ℝ) * p * (1 - p)) / (((n : ℝ) * p - (m : ℝ)) ^ 2) := by
  have hpos : 0 < ((n : ℝ) * p - (m : ℝ)) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hpoint : ∀ k ∈ Finset.range m,
      (((n : ℝ) * p - (m : ℝ)) ^ 2) * binomProb n p k ≤
        (((n : ℝ) * p - (k : ℝ)) ^ 2) * binomProb n p k := by
    intro k hk
    have hklt : (k : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk)
    have hnonneg : 0 ≤ binomProb n p k := by
      unfold binomProb
      positivity
    have habs : ((n : ℝ) * p - (m : ℝ)) ^ 2 ≤ ((n : ℝ) * p - (k : ℝ)) ^ 2 := by
      nlinarith
    exact mul_le_mul_of_nonneg_right habs hnonneg
  have hmn : m ≤ n := by
    have hle : (n : ℝ) * p ≤ (n : ℝ) := mul_le_of_le_one_right (by positivity) hp1
    have hmle : (m : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hmle
  have hsum_le : (∑ k ∈ Finset.range m,
      (((n : ℝ) * p - (m : ℝ)) ^ 2) * binomProb n p k) ≤
      ∑ k ∈ Finset.range (n + 1), (((n : ℝ) * p - (k : ℝ)) ^ 2) * binomProb n p k := by
    calc
      (∑ k ∈ Finset.range m, (((n : ℝ) * p - (m : ℝ)) ^ 2) * binomProb n p k)
          ≤ ∑ k ∈ Finset.range m, (((n : ℝ) * p - (k : ℝ)) ^ 2) * binomProb n p k :=
            Finset.sum_le_sum hpoint
      _ ≤ ∑ k ∈ Finset.range (n + 1), (((n : ℝ) * p - (k : ℝ)) ^ 2) * binomProb n p k := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk
              have hklt := Finset.mem_range.mp hk
              exact Finset.mem_range.mpr (by omega)
            · intro k hk hknot
              have hkge : m ≤ k := by
                by_contra hlt
                have hklt : k < m := by omega
                exact hknot (Finset.mem_range.mpr hklt)
              have hkle : k ≤ n := by exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
              have hnonneg : 0 ≤ binomProb n p k := by
                unfold binomProb
                positivity
              exact mul_nonneg (sq_nonneg _) hnonneg
  have hvar := binom_variance n p
  have hvar' : (∑ k ∈ Finset.range (n + 1), (((n : ℝ) * p - (k : ℝ)) ^ 2) * binomProb n p k) =
      (n : ℝ) * p * (1 - p) := by
    convert hvar using 1 ; apply Finset.sum_congr rfl ; intro k hk ; ring
  rw [hvar'] at hsum_le
  rw [← Finset.mul_sum] at hsum_le
  exact (le_div_iff₀ hpos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hsum_le)

end EJP.Lib.Probability
