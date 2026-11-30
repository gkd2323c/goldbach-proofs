import Mathlib
import Conjectures.Cuts.Task3b5d730214cde39610e5bf3f
import Conjectures.Cuts.Task1a9440c032dad8895d89bc0e_pnt

/-!
# The even-inclusive window, and the frozen statement at PNT precision

Second companion of `Conjectures.Cuts.Task1a9440c032dad8895d89bc0e`.  The first
companion, `Conjectures.Cuts.Task1a9440c032dad8895d89bc0e_pnt`, sharpens the
soft one-sided estimate from `S <= 19/24 N` down to `S <= (2/3 + eps) N` for
every `eps > 0`.  This file closes the remaining gap.

## The constant-matching problem, and how the sharper estimate removes it

Write `T N` for the centred sum of the frozen statement, `A N` for the
prime-pair mass and `S N` for the one-sided correction.  The verified soft
estimate gives `S N <= 19/24 N`, and `19/24 = 2/3 + 1/8`, so the constant
`1/8` is exactly the margin by which the one-sided estimate falls short of the
threshold the frozen statement is built around.  The frozen statement then asks
for a prime-pair mass `A N >= (1/8 + delta) N`, and the two deficits are the
same number: a mass bound with constant `c` is needed only for `c > 1/8`.

At prime-number-theorem precision the shortcoming disappears.  With
`S N <= (2/3 + eps) N` and `A N >= c N`,

    T N = A N - S N >= (c - 2/3 - eps) N,

and `T N >= (-2/3 + delta) N` follows as soon as `c >= eps + delta`.  Choosing
`eps = c / 2` and `delta = c / 2` leaves `c >= c`, which holds for every
`c > 0`.  So the prime-pair mass is needed with an *arbitrary* positive
constant, and the constant-matching problem between the one-sided estimate and
the frozen statement is gone.

## The shape of the open target

The open target `L-goldbach-dyadic-central-prime-mass` states its hypothesis on
the *even-inclusive* central window, whereas the frozen statement and the
one-sided estimate are phrased on the odd central window.  The two windows
carry the same prime-pair mass, and that is the content of
`central_mass_eq_odd_mass` below.

The reason is a single window-geometry observation: an even element `x` of the
central window can be prime only for `x = 2`, and `x = 2` lies in the central
window of `N` only when `N <= 3 * 2 = 6`.  So for `N >= 7` no even element of
the window is prime at all, and every even summand `w x * w (N - x)` vanishes.
This is the only place where the geometry of the window is used; everything
else in this file is algebra.

The threshold `7` is the smallest one for which *that* statement holds: `x = 2`
is prime and lies in the window for every `N` in `{3, 4, 5, 6}`.  The equality
of the two masses itself fails only for `N = 4` and `N = 5`, where `2` and
`N - 2` are both prime; `N = 6` already satisfies it.  The threshold used here
is the one the window lemma needs, so it is the same number in both places.
-/

open Finset

namespace Conjectures.Cuts.Task1a9440c032dad8895d89bc0e_pnt2_aux

open scoped BigOperators Classical

open Conjectures.Cuts.Task1a9440c032dad8895d89bc0e_pnt_aux

/-! ## The even-inclusive central window -/

/-- The even-inclusive central window of `N`: the window of the frozen
statement without the oddness restriction. -/
noncomputable def centralWindow (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun x => N ≤ 3 * x ∧ 3 * x ≤ 2 * N)

/-- **No even element of the central window is prime, once `N >= 7`.**
An even prime is `2`, and `2` lies in the central window of `N` only when
`N <= 6`. -/
theorem even_window_not_prime {N x : ℕ} (hN : 7 ≤ N) (hx : x ∈ centralWindow N)
    (heven : Even x) : ¬ Nat.Prime x := by
  intro hprime
  have hx2 : x = 2 := (Nat.Prime.even_iff hprime).1 heven
  have hxlo : N ≤ 3 * x := (Finset.mem_filter.mp hx).2.1
  rw [hx2] at hxlo
  omega

/-- For `N >= 7`, an even element of the central window contributes nothing to
the prime-pair mass. -/
theorem even_central_pair_zero {N x : ℕ} (hN : 7 ≤ N) (hx : x ∈ centralWindow N)
    (heven : Even x) : w x * w (N - x) = 0 := by
  have hnotprime : ¬ Nat.Prime x := even_window_not_prime hN hx heven
  simp [w, hnotprime]

/-- **The even-inclusive window and the odd window carry the same prime-pair
mass**, for `N >= 7`. -/
theorem central_mass_eq_odd_mass {N : ℕ} (hN : 7 ≤ N) :
    (∑ x ∈ centralWindow N, w x * w (N - x)) =
      ∑ x ∈ oddWindow N, w x * w (N - x) := by
  classical
  have hsplit : (∑ x ∈ (centralWindow N).filter (fun x : ℕ => x % 2 = 1), w x * w (N - x)) +
      (∑ x ∈ (centralWindow N).filter (fun x : ℕ => ¬ (x % 2 = 1)), w x * w (N - x)) =
      ∑ x ∈ centralWindow N, w x * w (N - x) :=
    Finset.sum_filter_add_sum_filter_not (s := centralWindow N)
      (p := fun x : ℕ => x % 2 = 1) (f := fun x : ℕ => w x * w (N - x))
  have hevenzero : (∑ x ∈ (centralWindow N).filter (fun x : ℕ => ¬ (x % 2 = 1)),
      w x * w (N - x)) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxc : x ∈ centralWindow N := (Finset.mem_filter.mp hx).1
    have heven : Even x := by
      have hne : ¬ (x % 2 = 1) := (Finset.mem_filter.mp hx).2
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · refine ⟨x / 2, ?_⟩
        have h1 := Nat.div_add_mod x 2
        omega
      · exact (hne h).elim
    exact even_central_pair_zero hN hxc heven
  have hfilter : (centralWindow N).filter (fun x : ℕ => x % 2 = 1) = oddWindow N := by
    ext x
    simp [centralWindow, oddWindow, Finset.filter_filter, and_assoc]
  rw [← hsplit, hevenzero, add_zero, hfilter]

/-! ## The centred sum -/

/-- **The centred sum is the pair mass minus the one-sided correction.**
This is the pointwise identity
`(w x - 2) * (w (N - x) - 2) = w x * w (N - x) - (2 w x + 2 w (N - x) - 4)`,
summed over the window; no reflection is needed for it. -/
theorem centered_sum_eq_pair_minus_correction (N : ℕ) :
    (∑ x ∈ oddWindow N, (w x - 2) * (w (N - x) - 2)) =
      (∑ x ∈ oddWindow N, w x * w (N - x)) -
        (∑ x ∈ oddWindow N, (2 * w x + 2 * w (N - x) - 4)) := by
  classical
  have hstep : ∀ x : ℕ, (w x - 2) * (w (N - x) - 2) =
      w x * w (N - x) - (2 * w x + 2 * w (N - x) - 4) := by
    intro x
    ring
  rw [Finset.sum_congr rfl (fun x _ => hstep x)]
  simp only [Finset.sum_sub_distrib]

/-! ## Assembly at prime-number-theorem precision -/

/-- **Assembly at prime-number-theorem precision.**  For every `c > 0` there is
`delta = c / 2 > 0` such that the frozen statement of
`L-goldbach-cut-1a9440c032dad8895d89bc0e` holds, on the strength of a
prime-pair mass `A >= c N` in the even-inclusive central window of `2^k` for
all sufficiently large `k`.

This is the same conclusion as
`Conjectures.Cuts.Task1a9440c032dad8895d89bc0e_aux.assembly`, but the
hypothesis is a mass bound with an *arbitrary* positive constant `c`, instead
of one exceeding `1/8`.  The improvement comes from the sharper one-sided
estimate: the verified soft bound `S <= 19/24 N` and the required threshold
`c > 1/8` leave exactly the same gap of `1/8`, while at `S <= (2/3 + eps) N`
the gap is `eps`, which can be made small relative to any `c > 0`. -/
theorem assembly_pnt {c : ℝ} (hc : 0 < c) {k₀ : ℕ}
    (hmass : ∀ k : ℕ, k₀ ≤ k →
      c * (2 : ℝ) ^ k ≤
        ∑ p ∈ centralWindow ((2 : ℕ) ^ k), w p * w ((2 : ℕ) ^ k - p)) :
    ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ x4 ≥ x3,
      ((-2 / 3 : ℝ) + x2) * (2 : ℝ) ^ x4 ≤
        ∑ x8 ∈ oddWindow ((2 : ℕ) ^ x4),
          (w x8 - 2) * (w ((2 : ℕ) ^ x4 - x8) - 2) := by
  classical
  -- the one-sided correction at PNT precision, with `eps = c / 2`
  obtain ⟨K, hK⟩ := one_sided_bound (c / 2) (by linarith)
  refine ⟨c / 2, by linarith, max (max k₀ K) 3, ?_⟩
  intro x4 hx4
  have hx4K : K ≤ x4 := le_trans (le_max_right k₀ K) (le_trans (le_max_left (max k₀ K) 3) hx4)
  have hx4k : k₀ ≤ x4 := le_trans (le_max_left k₀ K) (le_trans (le_max_left (max k₀ K) 3) hx4)
  have hx43 : 3 ≤ x4 := le_trans (le_max_right (max k₀ K) 3) hx4
  -- the window is large enough for the bridge
  have hN7 : 7 ≤ (2 : ℕ) ^ x4 := by
    have h1 : 8 ≤ (2 : ℕ) ^ 3 := by decide
    have h2 : (2 : ℕ) ^ 3 ≤ (2 : ℕ) ^ x4 := by
      exact Nat.pow_le_pow_right (n := 2) (by decide) hx43
    omega
  -- the one-sided estimate, spelled as in the frozen statement
  have hsoft : (∑ x ∈ oddWindow ((2 : ℕ) ^ x4),
        (2 * w x + 2 * w ((2 : ℕ) ^ x4 - x) - 4)) ≤
        (2 / 3 + c / 2) * (2 : ℝ) ^ x4 := by
    have hh := hK x4 hx4K
    simpa only [oddWindow, w] using hh
  -- the counting premise, transferred from the even-inclusive window
  have hmass' : c * (2 : ℝ) ^ x4 ≤
      ∑ p ∈ oddWindow ((2 : ℕ) ^ x4), w p * w ((2 : ℕ) ^ x4 - p) := by
    have hh := hmass x4 hx4k
    have hbridge := central_mass_eq_odd_mass hN7
    rw [← hbridge]
    exact hh
  -- the centred sum
  have hsum : (∑ x ∈ oddWindow ((2 : ℕ) ^ x4), (w x - 2) * (w ((2 : ℕ) ^ x4 - x) - 2))
      = (∑ x ∈ oddWindow ((2 : ℕ) ^ x4), w x * w ((2 : ℕ) ^ x4 - x))
        - (∑ x ∈ oddWindow ((2 : ℕ) ^ x4),
            (2 * w x + 2 * w ((2 : ℕ) ^ x4 - x) - 4)) :=
    centered_sum_eq_pair_minus_correction ((2 : ℕ) ^ x4)
  rw [hsum]
  linarith

end Conjectures.Cuts.Task1a9440c032dad8895d89bc0e_pnt2_aux
