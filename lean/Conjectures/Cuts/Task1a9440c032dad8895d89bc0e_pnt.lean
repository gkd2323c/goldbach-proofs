import Mathlib
import Conjectures.Cuts.Task3b5d730214cde39610e5bf3f

/-!
# The one-sided correction on the odd central window, at prime-number-theorem precision

Companion to `Conjectures.Cuts.Task1a9440c032dad8895d89bc0e`.  It sharpens the
soft one-sided estimate `S <= (19/24) * N` of
`Conjectures.Cuts.Task3b5d730214cde39610e5bf3f` to

    for every eps > 0 there is K such that for all k >= K,
      S (2^k) <= (2/3 + eps) * 2^k,

where `S N = sum over x in the odd central window of (2 w x + 2 w (N - x) - 4)`.

## Why `2/3` is the right constant

Write `m = N / 3` and `W = sum of w over the window`.  By the reflection
`x |-> N - x` the two one-sided masses agree, so `S N = 4 W - 4 |I N|`.  The
window carries at least `m / 2` odd integers and its prime-log mass is at most
`theta (2m+1) - theta (m)`, the prime-log mass of the interval `(m, 2m+1]`.
Since `theta x / x -> 1`, that interval carries `(1 + o(1)) m`, and hence

    S N / N  =  4 (1/3) - 4 (1/6)  =  2/3

asymptotically.  The constant `2/3` is therefore exactly the threshold the
frozen statement of `L-goldbach-cut-1a9440c032dad8895d89bc0e` is built around,
and pushing the one-sided estimate down to it removes the constant-matching
problem of that cut: with `S <= (2/3 + eps) N` the frozen statement asks for a
prime-pair mass `A >= c/2 * N` for an arbitrary positive `c`, so the constant
required on `A` is no longer matched against `1/8`.

The verified soft estimate `S <= (19/24) N` falls short of `2/3` by exactly
`1/8`, and the frozen cut needs a prime-pair mass of more than `1/8 * N`; the
two deficits are the same number, which is why the coarse route stalls.

Nothing here is short-interval specific: only the prime number theorem in the
form `theta x / x -> 1` is used, and that is available in Mathlib as
`Chebyshev.tendsto_theta_div_atTop` (inside `import Mathlib`, so no new import
and no new trust assumption enters the file).

This module holds the window and the reflection, so that the companion cut can
import it without importing the cut's own placeholder theorem.
-/

open Finset Filter
open scoped BigOperators Classical Topology

namespace Conjectures.Cuts.Task1a9440c032dad8895d89bc0e_pnt_aux

open Conjectures.Cuts.Task3b5d730214cde39610e5bf3f_aux

/-! ## The window and the weight -/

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

/-- The one-sided mass correction `S = ∑ (2 w x + 2 w (N - x) - 4)` is `4 W - 4 |I|`,
where `W` is the one-sided prime-log mass. -/
theorem one_sided_correction (N : ℕ) (hN : Even N) :
    (∑ x ∈ oddWindow N, (2 * w x + 2 * w (N - x) - 4)) =
      4 * (∑ x ∈ oddWindow N, w x) - 4 * (oddWindow N).card := by
  classical
  have hstep : ∀ x : ℕ, (2 * w x + 2 * w (N - x) - 4) = 2 * w x + 2 * w (N - x) - 4 := by
    intro x
    ring
  rw [Finset.sum_congr rfl (fun x _ => hstep x)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_w_reflection N hN]
  ring

/-! ## The prime number theorem in the needed form -/

/-- **Prime number theorem, two-sided.**  For every `eta > 0` and all sufficiently
large natural `m`,

    (1 - eta) * m <= theta m <= (1 + eta) * m.

This is `Chebyshev.tendsto_theta_div_atTop` read off with `tendsto_order`.  Only
natural arguments are used, and the threshold is taken above `1`, so the
division by `m` never runs into a zero denominator. -/
theorem pnt_bounds_nat (η : ℝ) (hη : 0 < η) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      (1 - η) * (m : ℝ) ≤ Chebyshev.theta (m : ℝ) ∧
        Chebyshev.theta (m : ℝ) ≤ (1 + η) * (m : ℝ) := by
  have h := (tendsto_order (f := fun x : ℝ ↦ Chebyshev.theta x / x) (a := (1 : ℝ))
    (x := atTop)).mp Chebyshev.tendsto_theta_div_atTop
  have hlo : ∀ᶠ x : ℝ in atTop, (1 - η) < Chebyshev.theta x / x := h.1 (1 - η) (by linarith)
  have hhi : ∀ᶠ x : ℝ in atTop, Chebyshev.theta x / x < (1 + η) := h.2 (1 + η) (by linarith)
  obtain ⟨A, hA⟩ := (eventually_atTop.1 hlo)
  obtain ⟨B, hB⟩ := (eventually_atTop.1 hhi)
  obtain ⟨M0, hM0⟩ := exists_nat_ge (max (max A B) 1)
  refine ⟨M0, fun m hm => ?_⟩
  have hM0' : (M0 : ℝ) ≥ max (max A B) 1 := by exact_mod_cast hM0
  have hm' : (M0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hA' : A ≤ (m : ℝ) := by
    exact ((le_max_left A B).trans (le_max_left (max A B) 1)).trans (hM0'.trans hm')
  have hB' : B ≤ (m : ℝ) := by
    exact ((le_max_right A B).trans (le_max_left (max A B) 1)).trans (hM0'.trans hm')
  have hmpos : 0 < (m : ℝ) := by
    have h1 : (M0 : ℝ) ≥ 1 := (le_max_right (max A B) 1).trans hM0'
    linarith
  constructor
  · have hlt : (1 - η) * (m : ℝ) < Chebyshev.theta (m : ℝ) := by
      have := (lt_div_iff₀ hmpos).mp (hA (m : ℝ) hA')
      linarith
    linarith
  · have hlt : Chebyshev.theta (m : ℝ) < (1 + η) * (m : ℝ) := by
      have := (div_lt_iff₀ hmpos).mp (hB (m : ℝ) hB')
      linarith
    linarith

/-! ## The Chebyshev function as a sum of the weight -/

/-- **The weight sums to `theta` over an initial segment.**  Since `w p` is
`log p` on the primes and `0` elsewhere, the sum of `w` over `Icc 0 m` is exactly
the Chebyshev function `theta m`. -/
theorem theta_eq_sum_w (m : ℕ) :
    Chebyshev.theta (m : ℝ) = ∑ x ∈ Finset.Icc 0 m, w x := by
  have hsub1 : Finset.Icc 0 ⌊(m : ℝ)⌋₊ ⊆ Finset.Icc 0 m := by
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hfl : ⌊(m : ℝ)⌋₊ ≤ m := by
      have := Nat.floor_le (R := ℝ) (a := (m : ℝ)) (by positivity)
      exact_mod_cast this
    exact hx.2.trans hfl
  have hsub2 : Finset.Icc 0 m ⊆ Finset.Icc 0 ⌊(m : ℝ)⌋₊ := by
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    refine ⟨hx.1, ?_⟩
    exact Nat.le_floor (α := ℝ) (a := (m : ℝ)) (n := x)
      (by exact_mod_cast hx.2)
  have hset : Finset.Icc 0 ⌊(m : ℝ)⌋₊ = Finset.Icc 0 m :=
    Finset.Subset.antisymm hsub1 hsub2
  rw [Chebyshev.theta_eq_sum_Icc, hset]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  rfl

/-- The prime-log mass of the interval `(m, 2m+1]` is the difference of two
`theta` values. -/
theorem theta_diff_Icc (m : ℕ) :
    Chebyshev.theta ((2 * m + 1 : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) =
      ∑ x ∈ Finset.Icc (m + 1) (2 * m + 1), w x := by
  rw [theta_eq_sum_w, theta_eq_sum_w]
  have hsub : (Finset.Icc 0 m) ⊆ (Finset.Icc 0 (2 * m + 1)) := by
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    refine ⟨hx.1, by omega⟩
  have hsdiff : Finset.Icc 0 (2 * m + 1) \ Finset.Icc 0 m = Finset.Icc (m + 1) (2 * m + 1) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      have h2' : ¬ (x ≤ m) := fun h3 => h2 ⟨h1.1, h3⟩
      exact ⟨by omega, h1.2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨Nat.zero_le x, h2⟩, ?_⟩
      intro h3
      omega
  have hmain := Finset.sum_sdiff hsub (f := fun p : ℕ => w p)
  rw [hsdiff] at hmain
  linarith

/-! ## The window sits inside the interval `(m, 2m+1]` -/

/-- Every admissible window point lies in `Ioc m (2m+1)`, where `m = N / 3`.
This is the window lemma of `Conjectures.Cuts.Task3b5d730214cde39610e5bf3f`. -/
theorem mem_window_Ioc {N x : ℕ} (h3 : ¬ 3 ∣ N)
    (hx : x ∈ (Finset.range (N + 1)).filter
      (fun x => N ≤ 3 * x ∧ 3 * x ≤ 2 * N ∧ x % 2 = 1)) :
    N / 3 < x ∧ x ≤ 2 * (N / 3) + 1 := by
  have hx' := (Finset.mem_filter.mp hx).2
  exact mem_interval h3 hx'.1 hx'.2.1

/-- The odd integers of `Ioc m (2m)` are admissible window points, and there are
at least `m / 2` of them.  Also the window lemma of
`Conjectures.Cuts.Task3b5d730214cde39610e5bf3f`. -/
theorem card_odd_ge (N : ℕ) (h3 : ¬ 3 ∣ N) :
    N / 3 / 2 ≤ ((Finset.range (N + 1)).filter
      (fun x => N ≤ 3 * x ∧ 3 * x ≤ 2 * N ∧ x % 2 = 1)).card := by
  refine le_trans (card_odd_Ioc (N / 3)) (Finset.card_le_card ?_)
  intro x hx
  exact odd_Ioc_subset h3 hx

/-! ## Elementary facts for the division by two -/

/-- For a natural number `m`, the quotient and remainder of the division by two
satisfy `m <= 2 * (m / 2) + 1`.  This is the natural-number form of the
inequality `4 |T| >= 2 m - 2` that the window size gives. -/
theorem le_two_mul_div_add_one (m : ℕ) : m ≤ 2 * (m / 2) + 1 := by
  have h1 : m = 2 * (m / 2) + m % 2 := Nat.div_add_mod m 2 |>.symm
  have h2 : m % 2 ≤ 1 := by omega
  omega
/-- Every natural number is at most the corresponding power of two. -/
theorem le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
    have h2 : k + 1 ≤ 2 ^ k + 1 := by omega
    have h3 : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
    have h4 : 2 ^ k + 1 ≤ 2 ^ k * 2 := by omega
    rw [h1]
    omega

/-! ## The purely real algebra of the bound

The combinatorial and analytic content of the main theorem is confined to the
lemmas above; what remains is an inequality between real numbers.  Isolating it
in its own lemma keeps `linarith` away from `Finset.filter` and `Nat.div`, which
is what made the elaboration of the original proof slow: every comparison of
atomic terms had to unfold those definitions. -/

/-- The real-number algebra behind `one_sided_bound`.

`W` is the prime-log mass of the window, `C` its cardinality, `m` the integer
third of `N`, and `θ_lo`, `θ_hi` the two Chebyshev endpoints. -/
private lemma one_sided_algebra {ε W C m N θ_lo θ_hi : ℝ}
    (hε : 0 < ε)
    (hW : W ≤ θ_hi - θ_lo)
    (hθlo : (1 - ε / 8) * m ≤ θ_lo)
    (hθhi : θ_hi ≤ (1 + ε / 8) * (2 * m + 1))
    (hcard : m ≤ 2 * C + 1)
    (hmN : m ≤ N / 3)
    (hNslack : 8 * (1 + ε / 8) / ε + 4 / ε ≤ N) :
    4 * W - 4 * C ≤ (2 / 3 + ε) * N := by
  have hident :
      4 * ((1 + ε / 8) * (2 * m + 1) - (1 - ε / 8) * m) - (2 * m - 2) =
        (2 + 12 * (ε / 8)) * m + 4 * (1 + ε / 8) + 2 := by ring
  have hstep : 4 * W - 4 * C ≤ (2 + 12 * (ε / 8)) * m + 4 * (1 + ε / 8) + 2 := by
    linarith
  have hmain : (2 + 12 * (ε / 8)) * m ≤ (2 / 3 + ε / 2) * N := by
    have h1 : (2 + 12 * (ε / 8)) * m ≤ (2 + 12 * (ε / 8)) * (N / 3) :=
      mul_le_mul_of_nonneg_left hmN (by positivity)
    have h2 : (2 + 12 * (ε / 8)) * (N / 3) = (2 / 3 + ε / 2) * N := by ring
    linarith
  have hslack : 4 * (1 + ε / 8) + 2 ≤ (ε / 2) * N := by
    have h1 : (ε / 2) * (8 * (1 + ε / 8) / ε + 4 / ε) ≤ (ε / 2) * N :=
      mul_le_mul_of_nonneg_left hNslack (by positivity)
    have h2 : (ε / 2) * (8 * (1 + ε / 8) / ε + 4 / ε) = 4 * (1 + ε / 8) + 2 := by
      field_simp
      ring
    linarith
  have hsum : (2 / 3 + ε / 2) * N + (ε / 2) * N = (2 / 3 + ε) * N := by ring
  linarith

/-! ## The one-sided bound at prime-number-theorem precision -/

/-- **The one-sided correction on the odd central window, at PNT precision.**
For every `eps > 0` and all sufficiently large `k`,

    S (2^k) <= (2/3 + eps) * 2^k.

Here `S N` is the sum of `2 w x + 2 w (N - x) - 4` over the odd central window,
`w p = log p` on the primes and `0` elsewhere.

This improves the verified soft estimate `S <= (19/24) N` of
`Conjectures.Cuts.Task3b5d730214cde39610e5bf3f` down to the threshold `2/3`
that the frozen statement of `L-goldbach-cut-1a9440c032dad8895d89bc0e` is
built around.  The proof uses only the prime number theorem in the form
`theta x / x -> 1`; no short-interval estimate is involved. -/
theorem one_sided_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (∑ x ∈ oddWindow ((2 : ℕ) ^ k),
        (2 * w x + 2 * w ((2 : ℕ) ^ k - x) - 4)) ≤
        (2 / 3 + ε) * (2 : ℝ) ^ k := by
  set η : ℝ := ε / 8 with hηdef
  have hη : 0 < η := by
    dsimp [η]
    positivity
  obtain ⟨M, hM⟩ := pnt_bounds_nat η hη
  -- the threshold must dominate both the PNT threshold and the slack terms
  -- `4 (1 + eta) + 2 <= (eps / 2) * N`
  obtain ⟨N0, hN0⟩ := exists_nat_ge (8 * (1 + η) / ε + 4 / ε)
  refine ⟨max (M + 2) N0, fun k hk => ?_⟩
  have hkM : M ≤ k := by
    have h1 : M + 2 ≤ max (M + 2) N0 := le_max_left _ _
    have h2 : max (M + 2) N0 ≤ k := hk
    omega
  have hkN0 : N0 ≤ k := by
    have h1 : N0 ≤ max (M + 2) N0 := le_max_right _ _
    have h2 : max (M + 2) N0 ≤ k := hk
    omega
  set N : ℕ := (2 : ℕ) ^ k with hN
  have hN3 : ¬ 3 ∣ N := by
    intro h
    have := Nat.prime_three.dvd_of_dvd_pow h
    exact absurd this (by decide)
  have hNbig : 3 ≤ N := by
    have h1 : (3 : ℕ) ≤ 2 ^ (M + 2) := by
      have h3 : (3 : ℕ) ≤ 2 ^ 2 := by decide
      have h4 : 2 ≤ M + 2 := by omega
      have h5 : 2 ^ 2 ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (n := 2) (by decide) h4
      omega
    have h2 : 2 ^ (M + 2) ≤ 2 ^ k := by
      apply Nat.pow_le_pow_right (n := 2) (by decide)
      omega
    rw [← hN] at h2
    omega
  have hNbig : 3 ≤ N := by
    have h1 : (3 : ℕ) ≤ 2 ^ (M + 2) := by
      have h3 : (3 : ℕ) ≤ 2 ^ 2 := by decide
      have h4 : 2 ≤ M + 2 := by omega
      have h5 : 2 ^ 2 ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (n := 2) (by decide) h4
      omega
    have h2 : 2 ^ (M + 2) ≤ 2 ^ k := by
      apply Nat.pow_le_pow_right (n := 2) (by decide)
      omega
    rw [← hN] at h2
    omega
  have hm1 : 1 ≤ N / 3 := by
    -- `N = 2^k` with `k >= 2`, so `N >= 4 >= 3`.  `omega` cannot see this on
    -- its own: it treats `2^k` as an atom and needs the exponent bound.
    have h3 : 3 * 1 ≤ N := by
      omega
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr h3
  set m : ℕ := N / 3 with hm
  -- the window as a Finset
  set T : Finset ℕ := (Finset.range (N + 1)).filter
    (fun x => N ≤ 3 * x ∧ 3 * x ≤ 2 * N ∧ x % 2 = 1) with hT
  -- `S = 4 W - 4 |T|` with `W` the one-sided mass
  have hS : (∑ x ∈ T, (2 * w x + 2 * w (N - x) - 4)) =
      4 * (∑ x ∈ T, w x) - 4 * (T.card : ℝ) := by
    have hN_even : Even N := by
      have h1 : 1 ≤ k := by
        have : (2 : ℕ) ≤ 2 ^ (M + 2) := by
          have h4 : 1 ≤ M + 2 := by omega
          exact Nat.pow_le_pow_right (n := 2) (by decide) h4
        have : 2 ^ (M + 2) ≤ 2 ^ k := by
          apply Nat.pow_le_pow_right (n := 2) (by decide)
          omega
        omega
      obtain ⟨k', hk'⟩ : ∃ k', (2 : ℕ) ^ k = k' + k' := ⟨2 ^ (k - 1), by
        have hsucc : (2 : ℕ) ^ k = 2 ^ (k - 1) * 2 := by
          have h2 : (k - 1) + 1 = k := by omega
          rw [← pow_succ, h2]
        rw [hsucc]
        ring⟩
      show Even ((2 : ℕ) ^ k)
      exact ⟨k', hk'⟩
    have hone := one_sided_correction N hN_even
    exact hone
  -- `W` is bounded by the prime-log mass of `(m, 2m+1]`
  have hmemI : ∀ x ∈ T, N / 3 < x ∧ x ≤ 2 * (N / 3) + 1 := by
    intro x hx
    exact mem_window_Ioc hN3 hx
  have hW : (∑ x ∈ T, w x) ≤ ∑ x ∈ Finset.Icc (m + 1) (2 * m + 1), w x := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => w_nonneg i)
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have hmem := hmemI x hx
    rw [Finset.mem_Icc]
    constructor
    · omega
    · omega
  have hW' : (∑ x ∈ Finset.Icc (m + 1) (2 * m + 1), w x) =
      Chebyshev.theta ((2 * m + 1 : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) := by
    exact (theta_diff_Icc m).symm
  -- the PNT bounds
  have hM3 : M ≤ m := by
    have h3 : M * 3 ≤ N := by
      calc M * 3 ≤ M * 4 := by omega
        _ ≤ 2 ^ M * 4 := Nat.mul_le_mul_right 4 (Nat.le_of_lt Nat.lt_two_pow_self)
        _ = 2 ^ (M + 2) := by rw [pow_add]; ring
        _ ≤ 2 ^ k := by
          apply Nat.pow_le_pow_right (n := 2) (by decide)
          omega
        _ = N := hN
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr h3
  have hθlo : (1 - η) * (m : ℝ) ≤ Chebyshev.theta (m : ℝ) := by
    exact (hM m hM3).1
  have hθhi : Chebyshev.theta ((2 * m + 1 : ℕ) : ℝ) ≤
      (1 + η) * ((2 * m + 1 : ℕ) : ℝ) := by
    have hM3' : M ≤ 2 * m + 1 := by omega
    exact (hM (2 * m + 1) hM3').2
  -- the window has at least m / 2 points
  have hcard : m / 2 ≤ T.card := by
    have h := card_odd_ge N hN3
    have h' : N / 3 / 2 = m / 2 := rfl
    rw [h'] at h
    have hT : T = (Finset.range (N + 1)).filter
        (fun x => N ≤ 3 * x ∧ 3 * x ≤ 2 * N ∧ x % 2 = 1) := rfl
    rw [← hT] at h
    exact h
  -- assemble
  have hNcast : (N : ℝ) = (2 : ℝ) ^ k := by
    show (((2 : ℕ) ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k
    rw [Nat.cast_pow]
    norm_num
  have hmbound : (m : ℝ) ≤ (N : ℝ) / 3 := by
    have h1 : (N / 3 : ℕ) * 3 ≤ N := Nat.div_mul_le_self N 3
    have h2 : ((N / 3 : ℕ) : ℝ) * 3 ≤ (N : ℝ) := by exact_mod_cast h1
    have h3 : ((N / 3 : ℕ) : ℝ) = (m : ℝ) := by rw [hm]
    rw [h3] at h2
    linarith
  have hshow : (∑ x ∈ oddWindow N, (2 * w x + 2 * w (N - x) - 4)) =
      (∑ x ∈ T, (2 * w x + 2 * w (N - x) - 4)) := rfl
  rw [hshow]
  have hS' : (∑ x ∈ T, (2 * w x + 2 * w (N - x) - 4)) =
      4 * (∑ x ∈ T, w x) - 4 * (T.card : ℝ) := hS
  rw [hS']
  have hW' : (∑ x ∈ Finset.Icc (m + 1) (2 * m + 1), w x) =
      Chebyshev.theta ((2 * m + 1 : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) :=
    (theta_diff_Icc m).symm
  have hθlo' : (1 - η) * (m : ℝ) ≤ Chebyshev.theta (m : ℝ) := hθlo
  have hθhi' : Chebyshev.theta ((2 * m + 1 : ℕ) : ℝ) ≤
      (1 + η) * ((2 * m + 1 : ℕ) : ℝ) := hθhi
  have hstep : (1 + η) * ((2 * m + 1 : ℕ) : ℝ) - (1 - η) * (m : ℝ) =
      (1 + 3 * η) * (m : ℝ) + (1 + η) := by
    have h1 : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
      exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) (by omega)
    rw [h1]
    ring
  -- The window carries at least `m / 2` odd points, so `4 |T| >= 2 m - 2`,
  -- i.e. `m <= 2 |T| + 1`.
  have hcard' : (m : ℝ) ≤ 2 * (T.card : ℝ) + 1 := by
    have h1 : (m : ℕ) ≤ 2 * (m / 2) + 1 := le_two_mul_div_add_one m
    have h2 : m / 2 ≤ T.card := hcard
    have h3 : (m : ℝ) ≤ 2 * (((m / 2 : ℕ) : ℝ)) + 1 := by
      have h3' : ((2 * (m / 2) + 1 : ℕ) : ℝ) = 2 * (((m / 2 : ℕ) : ℝ)) + 1 := by
        rw [Nat.cast_add, Nat.cast_mul]
        norm_num
      rw [← h3']
      exact Nat.cast_le.mpr h1
    have h4 : ((m / 2 : ℕ) : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr h2
    linarith
  -- the window mass, bounded by the prime-log mass of `(m, 2m+1]`
  have hWuse : (∑ x ∈ T, w x) ≤ ((1 + 3 * η) * (m : ℝ) + (1 + η)) := by
    have h2 : (∑ x ∈ Finset.Icc (m + 1) (2 * m + 1), w x) =
        Chebyshev.theta ((2 * m + 1 : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) := hW'
    have h3 : Chebyshev.theta ((2 * m + 1 : ℕ) : ℝ) ≤
        (1 + η) * ((2 * m + 1 : ℕ) : ℝ) := hθhi'
    have h4 : (1 - η) * (m : ℝ) ≤ Chebyshev.theta (m : ℝ) := hθlo'
    have h5 : (1 + η) * ((2 * m + 1 : ℕ) : ℝ) - (1 - η) * (m : ℝ) =
        (1 + 3 * η) * (m : ℝ) + (1 + η) := hstep
    linarith [hW, h2, h3, h4, h5]
  -- the slack is absorbed once `N` is large enough
  have hNslack : (8 * (1 + η) / ε + 4 / ε : ℝ) ≤ (N : ℝ) := by
    have hN0' : (N0 : ℝ) ≥ 8 * (1 + η) / ε + 4 / ε := by exact_mod_cast hN0
    have hpow : (N0 : ℕ) ≤ N := by
      have h1 : (2 : ℕ) ^ k ≥ k := le_two_pow k
      rw [hN]
      omega
    have hpow2 : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpow
    exact hN0'.trans hpow2
  -- the purely real algebra
  have hreal : 4 * (∑ x ∈ T, w x) - 4 * (T.card : ℝ) ≤ (2 / 3 + ε) * (N : ℝ) := by
    apply one_sided_algebra (ε := ε) (hε := hε)
      (W := ∑ x ∈ T, w x) (C := (T.card : ℝ)) (m := m) (N := N)
      (θ_lo := Chebyshev.theta (m : ℝ)) (θ_hi := Chebyshev.theta ((2 * m + 1 : ℕ) : ℝ))
    · -- W <= theta_hi - theta_lo
      have h1 : (∑ x ∈ T, w x) ≤ ∑ x ∈ Finset.Icc (m + 1) (2 * m + 1), w x := hW
      have h2 : (∑ x ∈ Finset.Icc (m + 1) (2 * m + 1), w x) =
          Chebyshev.theta ((2 * m + 1 : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) := hW'
      linarith
    · -- (1 - eps/8) * m <= theta_lo
      have h1 : (1 - ε / 8) * (m : ℝ) = (1 - η) * (m : ℝ) := by rw [hηdef]
      rw [h1]
      exact hθlo
    · -- theta_hi <= (1 + eps/8) * (2*m+1)
      have h1 : (1 + ε / 8) * (2 * m + 1 : ℝ) = (1 + η) * ((2 * m + 1 : ℕ) : ℝ) := by
        rw [hηdef]
        push_cast
        ring
      rw [h1]
      exact hθhi
    · -- m <= 2 * C + 1
      exact hcard'
    · -- m <= N / 3
      exact hmbound
    · -- slack threshold
      exact hNslack
  rw [hNcast] at hreal
  exact hreal

end Conjectures.Cuts.Task1a9440c032dad8895d89bc0e_pnt_aux
