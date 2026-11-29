import Mathlib

/-!
# Cut `L-goldbach-cut-1a9440c032dad8895d89bc0e`

Frozen target.  For `N = 2^k` and the odd central window
`I N = {x : N <= 3*x, 3*x <= 2*N, x odd}`, with `w m = log m` on primes and `0`
elsewhere, one needs a fixed `delta > 0` such that for all sufficiently large `k`

    ((-2 / 3 : ℝ) + delta) * N  <=  sum over x in I N of (w x - 2) * (w (N - x) - 2).

This file records the reduction of that sum to three separate estimates.

## Status of this file

The helper lemmas below are complete and compile.  The final theorem still carries a
placeholder, so this file is **not** in a state that may be sent to the research
desk: the submission guard rejects any file containing that keyword.  The file is
kept on the task branch as intermediate progress for the next session.

The missing input is stated in the last section below.

## The algebraic shape

Write `A N = sum over x in I N of w x * w (N - x)` for the central prime-pair mass,
`S N = sum over x in I N of w x` for the prime logarithmic mass inside the window,
and `|I N|` for the window size.  Since the reflection `x ↦ N - x` is a bijection of
`I N` onto itself,

    sum over x in I N of (w x - 2) * (w (N - x) - 2) = A N - 4 * S N + 4 * |I N|.

The target therefore follows from three separate bounds: a lower bound on the
prime-pair mass `A N`, an upper bound on the prime mass `S N`, and the exact size
of the odd window.

## What is still missing

The lower bound on `A N` is the arithmetic content: it is the classical count of
prime pairs with both endpoints inside the central window of a dyadic target, and
the research desk has it recorded as the open counting premise of the route.
None of the verified modules of the site supplies a pointwise count of that kind.
-/

open Finset

namespace Conjectures.Cuts.Task1a9440c032dad8895d89bc0e_aux

open scoped BigOperators Classical

/-- The prime logarithmic weight used by the frozen statement. -/
noncomputable def w (m : ℕ) : ℝ := if Nat.Prime m then Real.log (m : ℝ) else 0

theorem w_nonneg (m : ℕ) : 0 ≤ w m := by
  dsimp [w]
  split_ifs with h
  · refine Real.log_nonneg ?_
    have h2 : 2 ≤ m := h.two_le
    exact_mod_cast (by omega : 1 ≤ m)
  · norm_num

/-- The odd central window of the target `N`, spelled with the same oddness test as
the frozen statement. -/
noncomputable def oddWindow (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun x => N ≤ 3 * x ∧ 3 * x ≤ 2 * N ∧ x % 2 = 1)

/-- Membership in the window is the conjunction of the three frozen conditions. -/
theorem mem_oddWindow (N x : ℕ) :
    x ∈ oddWindow N ↔ x ≤ N ∧ N ≤ 3 * x ∧ 3 * x ≤ 2 * N ∧ Odd x := by
  simp only [oddWindow, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hr, h⟩
    have hlt : x < N + 1 := hr
    have hle : x ≤ N := by omega
    exact ⟨hle, h.1, h.2.1, Nat.odd_iff.mpr h.2.2⟩
  · rintro ⟨hle, h1, h2, hodd⟩
    refine ⟨?_, ?_⟩
    · omega
    · exact ⟨h1, h2, Nat.odd_iff.mp hodd⟩

/-- For an even target the reflection preserves oddness. -/
theorem odd_sub_of_even {N x : ℕ} (hN : Even N) (hle : x ≤ N) (hx : Odd x) :
    Odd (N - x) := Nat.Even.sub_odd hle hN hx

/-- The reflection `x ↦ N - x` maps the odd window onto itself. -/
theorem mem_oddWindow_iff (N x : ℕ) (hN : Even N) :
    x ∈ oddWindow N ↔ N - x ∈ oddWindow N := by
  constructor
  · intro hx
    rw [mem_oddWindow] at hx
    rw [mem_oddWindow]
    refine ⟨?_, ?_, ?_, odd_sub_of_even hN hx.1 hx.2.2.2⟩
    · omega
    · omega
    · omega
  · intro hx
    rw [mem_oddWindow] at hx
    rw [mem_oddWindow]
    have hle : x ≤ N := by
      by_contra hcon
      have hgt : N < x := Nat.lt_of_not_ge hcon
      have hmod : (N - x) % 2 = 1 := Nat.odd_iff.mp hx.2.2.2
      have hzero : N - x = 0 := by omega
      rw [hzero] at hmod
      norm_num at hmod
    have hiff : Odd (N - x) ↔ (Odd x ↔ Even N) := Nat.odd_sub' hle
    have hodd : Odd x := (hiff.mp hx.2.2.2).mpr hN
    have hsub : Odd (N - x) := odd_sub_of_even hN hle hodd
    refine ⟨?_, ?_, ?_, hodd⟩
    · omega
    · omega
    · omega

/-- The window is closed under reflection, so the two prime masses agree. -/
theorem sum_w_reflection (N : ℕ) (hN : Even N) :
    (∑ x ∈ oddWindow N, w (N - x)) = ∑ x ∈ oddWindow N, w x := by
  classical
  have hmem : ∀ a ∈ oddWindow N, N - a ∈ oddWindow N :=
    fun a ha => (mem_oddWindow_iff N a hN).1 ha
  have hinjs : Set.InjOn (fun a : ℕ => N - a) ↑(oddWindow N) := by
    intro a ha b hb hab
    have hba := (mem_oddWindow N a).mp ha
    have hbb := (mem_oddWindow N b).mp hb
    have h1 : N - a = N - b := hab
    omega
  have himg : (oddWindow N).image (fun a : ℕ => N - a) = oddWindow N := by
    apply Finset.ext
    intro b
    constructor
    · intro hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact (mem_oddWindow_iff N a hN).1 ha
    · intro hb
      have hb' := (mem_oddWindow N b).mp hb
      refine Finset.mem_image.mpr ⟨N - b, (mem_oddWindow_iff N b hN).1 hb, ?_⟩
      omega
  rw [← Finset.sum_image (M := ℝ) (f := fun a : ℕ => w a)
    (g := fun a : ℕ => N - a) hinjs]
  rw [himg]

/-- The sum of the centered weights splits into the pair mass, the prime mass and
the window size. -/
theorem centered_sum_decompose (N : ℕ) (hN : Even N) :
    (∑ x ∈ oddWindow N, (w x - 2) * (w (N - x) - 2)) =
      (∑ x ∈ oddWindow N, w x * w (N - x)) - 4 * (∑ x ∈ oddWindow N, w x)
        + 4 * (oddWindow N).card := by
  classical
  have hstep : ∀ x : ℕ, (w x - 2) * (w (N - x) - 2) =
      w x * w (N - x) - 2 * w x - 2 * w (N - x) + 4 := by
    intro x
    ring
  rw [Finset.sum_congr rfl (fun x _ => hstep x)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_w_reflection N hN]
  ring

/-- The pair mass is nonnegative. -/
theorem pair_mass_nonneg (N : ℕ) : 0 ≤ ∑ x ∈ oddWindow N, w x * w (N - x) := by
  classical
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (w_nonneg x) (w_nonneg (N - x)))

end Conjectures.Cuts.Task1a9440c032dad8895d89bc0e_aux

open Conjectures.Cuts.Task1a9440c032dad8895d89bc0e_aux

theorem Conjectures.Cuts.Task1a9440c032dad8895d89bc0e :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         have x6 : ℕ := (2 : ℕ) ^ x4;         have x7 : Finset ℕ := {x7 ∈ Finset.range (x6 + (1 : ℕ)) | x6 ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x6 ∧ x7 % (2 : ℕ) = (1 : ℕ)};         ((-2 / 3 : ℝ) + x2) * ↑x6 ≤ ∑ x8 ∈ x7, (x1 x8 - (2 : ℝ)) * (x1 (x6 - x8) - (2 : ℝ))) := by
  sorry
