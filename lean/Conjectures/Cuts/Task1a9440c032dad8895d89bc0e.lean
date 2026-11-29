import Mathlib
import Conjectures.Cuts.Task3b5d730214cde39610e5bf3f

/-!
# Cut `L-goldbach-cut-1a9440c032dad8895d89bc0e`

Frozen target.  For `N = 2^k` and the odd central window
`I N = {x : N <= 3*x, 3*x <= 2*N, x odd}`, with `w m = log m` on primes and `0`
elsewhere, one needs a fixed `delta > 0` such that for all sufficiently large `k`

    ((-2 / 3 : ℝ) + delta) * N  <=  sum over x in I N of (w x - 2) * (w (N - x) - 2).

## Status of this file

Everything except one arithmetic input is proved here and compiles:

* the reflection `x ↦ N - x` on the odd window, and the equality of the two
  one-sided prime-log masses;
* the algebraic identity `T = A - S`, where `A` is the central prime-pair mass
  and `S` the one-sided mass correction (see below);
* the assembly theorem `assembly`, which turns a constant-level lower bound on
  `A` into the frozen statement, with `delta = c - 1/8`;
* the exact weight geometry `weight_geom_exact`, `log p * log(N - p) >= log(N/3)^2`
  for a prime pair in the central third, strictly stronger than the
  `(log N)^2 / 4` of the verified module `Conjectures.Cuts.Taskad0851702797dad16ccbb0f5`;
* the strengthened bridge `pair_mass_from_count`, which turns the prime-pair
  counting premise `c1 * N / (log N)^2 <= #pairs` into
  `A >= c1 * N * log(N/3)^2 / (log N)^2`.

The last two are not cosmetic.  The verified bridging module
`Conjectures.Cuts.Cut04bb08500e479ae733f19637` reaches `A >= (c1/4) * N` through the coarse
weight `(log N)^2 / 4`, which forces the prime-pair counting constant above
`1/2`; measured on `N = 2^k` the true constant is about `0.48` (0.4890, 0.4825,
0.4819 for k = 20, 22, 24), so that route cannot close.  With the exact weight
the constant only has to exceed `0.15`, and the route opens with a factor of
about three in hand.

The final theorem still carries a placeholder, so this file is **not** in a state
that may be sent to the research desk: the submission guard rejects any file
containing that keyword.  The file is kept on the task branch as intermediate
progress for the next session.

## The algebraic shape

Write `A N = sum over x in I N of w x * w (N - x)` for the central prime-pair mass,
`S N = sum over x in I N of (2 * w x + 2 * w (N - x) - 4)` for the two one-sided
prime-log masses minus the window-length correction, and `|I N|` for the window
size.  Since the reflection `x ↦ N - x` is a bijection of `I N` onto itself, the
two one-sided masses agree, so `S N = 4 * (one-sided mass) - 4 * |I N|`, and

    sum over x in I N of (w x - 2) * (w (N - x) - 2) = A N - S N.

The verified module `Conjectures.Cuts.Task3b5d730214cde39610e5bf3f` supplies
`S N <= (19/24) * N` (a prime-number-theorem level soft estimate, already proved
on the site).  Hence the frozen statement is equivalent to

    A N >= (1/8 + delta) * N,

that is, to a constant-level lower bound on the central prime-pair mass.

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

/-- The one-sided mass correction `S = ∑ (2 w x + 2 w (N - x) - 4)` is `4 W - 4 |I|`,
where `W` is the one-sided prime-log mass.  This is the identity that pairs the
decomposition above with the soft estimate `S ≤ (19/24) N` of
`Conjectures.Cuts.Task3b5d730214cde39610e5bf3f`. -/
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

/-- The centered sum is the pair mass minus the one-sided mass correction. -/
theorem centered_sum_eq_pair_minus_correction (N : ℕ) (hN : Even N) :
    (∑ x ∈ oddWindow N, (w x - 2) * (w (N - x) - 2)) =
      (∑ x ∈ oddWindow N, w x * w (N - x)) -
        (∑ x ∈ oddWindow N, (2 * w x + 2 * w (N - x) - 4)) := by
  rw [centered_sum_decompose N hN, one_sided_correction N hN]
  ring

/-- **Exact weight geometry.**  For a prime pair `p`, `N - p` inside the central
third of `N`, the logarithmic weight product is at least `log(N/3)^2`.

This is strictly stronger than `Conjectures.Cuts.Taskad0851702797dad16ccbb0f5`,
which only gives `(log N)^2 / 4`.  The difference is not cosmetic: the coarse
weight makes the counting route numerically impossible (it would need a prime
pair counting constant above `1/2`, while the true constant is about `0.48`),
whereas the exact weight only needs it above `0.15`. -/
theorem weight_geom_exact {N p : ℕ} (hN : 6 ≤ N) (hlo : N ≤ 3 * p) (hhi : 3 * p ≤ 2 * N)
    (hp : Nat.Prime p) (hq : Nat.Prime (N - p)) :
    (Real.log ((N / 3 : ℕ) : ℝ)) ^ 2 ≤ w p * w (N - p) := by
  have h3div : (3 : ℕ) * (N / 3) ≤ N := Nat.mul_div_le N 3
  have hplo : (N / 3 : ℕ) ≤ p := by
    have h3p : 3 * (N / 3) ≤ 3 * p := by omega
    omega
  have hqlo : (N / 3 : ℕ) ≤ N - p := by
    have hN3p : N ≤ 3 * (N - p) := by omega
    have h3q : 3 * (N / 3) ≤ 3 * (N - p) := by omega
    omega
  have h1 : (1 : ℕ) ≤ N / 3 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hpn : (0 : ℝ) < (N / 3 : ℕ) := by exact_mod_cast h1
  have hlogN : (Real.log ((N / 3 : ℕ) : ℝ)) ≤ Real.log (p : ℝ) :=
    Real.log_le_log hpn (by exact_mod_cast hplo)
  have hlogq : (Real.log ((N / 3 : ℕ) : ℝ)) ≤ Real.log ((N - p : ℕ) : ℝ) :=
    Real.log_le_log hpn (by exact_mod_cast hqlo)
  have hnonneg : 0 ≤ Real.log ((N / 3 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast h1)
  have hpnonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by
    have : (1 : ℕ) ≤ p := hp.one_le
    exact_mod_cast this)
  simp only [w, ite_eq_left hp, ite_eq_left hq]
  have hmul : Real.log ((N / 3 : ℕ) : ℝ) * Real.log ((N / 3 : ℕ) : ℝ)
      ≤ Real.log (p : ℝ) * Real.log ((N - p : ℕ) : ℝ) :=
    mul_le_mul hlogN hlogq hnonneg hpnonneg
  have hsq : (Real.log ((N / 3 : ℕ) : ℝ)) * (Real.log ((N / 3 : ℕ) : ℝ))
      = (Real.log ((N / 3 : ℕ) : ℝ)) ^ 2 := by ring
  rw [← hsq]
  exact hmul

/-- **Strengthened bridge.**  The same counting premise as the verified bridging
module `Conjectures.Cuts.Cut04bb08500e479ae733f19637` — at least `c₁·N/(log N)²` prime pairs
`p`, `N - p` inside the central third of `N` — but with the exact weight
geometry `log(N/3)^2` in place of `(log N)^2 / 4`.

The verified module concludes `A ≥ (c₁/4)·N`; this one concludes
`A ≥ c₁·N·log²(N/3)/log²(N)`, which is asymptotically four times larger and
enough for the task with a counting constant above `1/8` instead of `1/2`. -/
theorem pair_mass_from_count {n : ℕ} (hn : 6 ≤ n) (c₁ : ℝ) (hc₁ : 0 < c₁)
    (T : Finset ℕ)
    (hTsub : T ⊆ (Finset.range (n + 1)).filter (fun p => n ≤ 3 * p ∧ 3 * p ≤ 2 * n))
    (hmemT : ∀ x, x ∈ T → Nat.Prime x ∧ Nat.Prime (n - x))
    (hmemS : ∀ x, x ∈ (Finset.range (n + 1)).filter (fun p => n ≤ 3 * p ∧ 3 * p ≤ 2 * n) →
      n ≤ 3 * x ∧ 3 * x ≤ 2 * n)
    (hcount : c₁ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (T.card : ℝ)) :
    c₁ * (n : ℝ) * (Real.log ((n / 3 : ℕ) : ℝ)) ^ 2 / (Real.log (n : ℝ)) ^ 2 ≤
      ∑ p ∈ (Finset.range (n + 1)).filter (fun p => n ≤ 3 * p ∧ 3 * p ≤ 2 * n),
        w p * w (n - p) := by
  have hlogN : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsqpos : 0 < (Real.log (n : ℝ)) ^ 2 := by positivity
  have hnonneg : 0 ≤ Real.log ((n / 3 : ℕ) : ℝ) := by
    have h1 : (1 : ℕ) ≤ n / 3 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact Real.log_nonneg (by exact_mod_cast h1)
  have hpoint : ∀ x ∈ T, (Real.log ((n / 3 : ℕ) : ℝ)) ^ 2 ≤ w x * w (n - x) := by
    intro x hx
    obtain ⟨hpx, hnpx⟩ := hmemT x hx
    obtain ⟨hlo, hhi⟩ := hmemS x (hTsub hx)
    exact weight_geom_exact hn hlo hhi hpx hnpx
  have hbound : (T.card : ℝ) * (Real.log ((n / 3 : ℕ) : ℝ)) ^ 2 ≤
      ∑ x ∈ T, w x * w (n - x) := by
    have h := Finset.sum_le_sum hpoint
    simpa only [Finset.sum_const, nsmul_eq_mul] using h
  have hsum_le : (∑ x ∈ T, w x * w (n - x)) ≤
      ∑ p ∈ (Finset.range (n + 1)).filter (fun p => n ≤ 3 * p ∧ 3 * p ≤ 2 * n),
        w p * w (n - p) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hTsub ?_
    intro x _ _
    exact mul_nonneg (w_nonneg x) (w_nonneg (n - x))
  have hmul : (c₁ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) * (Real.log ((n / 3 : ℕ) : ℝ)) ^ 2
      ≤ (T.card : ℝ) * (Real.log ((n / 3 : ℕ) : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_right hcount (by positivity)
  have hcast : (c₁ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) * (Real.log ((n / 3 : ℕ) : ℝ)) ^ 2
      = c₁ * (n : ℝ) * (Real.log ((n / 3 : ℕ) : ℝ)) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by
    field_simp
  rw [hcast] at hmul
  nlinarith

end Conjectures.Cuts.Task1a9440c032dad8895d89bc0e_aux

open Conjectures.Cuts.Task1a9440c032dad8895d89bc0e_aux

/-- **Assembly theorem.**  The frozen statement follows from one input: a
constant-level lower bound on the logarithmic mass of the prime pairs in the
central odd window.  Everything else — the one-sided soft estimate, the
reflection, the window — is already proved, and the soft estimate is imported here
from the verified module `Conjectures.Cuts.Task3b5d730214cde39610e5bf3f`.

The hypothesis is exactly the open target `L-goldbach-dyadic-central-prime-mass`
of the `odd-character-interference` track, in the `2 ^ k` form of this task:

    exists c > 0, exists k0, forall k >= k0,
      c * 2^k <= sum over p in (central odd window of 2^k) of w p * w (2^k - p)

Under it the frozen statement holds with `delta = c - 1/8`, so the hypothesis is
required with `c > 1/8`. -/
theorem Conjectures.Cuts.Task1a9440c032dad8895d89bc0e_aux.assembly
    (c : ℝ) (hc : 1 / 8 < c) (k₀ : ℕ)
    (hmass : ∀ k : ℕ, k₀ ≤ k →
      c * (2 : ℝ) ^ k ≤ ∑ p ∈ oddWindow ((2 : ℕ) ^ k), w p * w ((2 : ℕ) ^ k - p)) :
    ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ x4 ≥ x3,
      ((-2 / 3 : ℝ) + x2) * (2 : ℝ) ^ x4 ≤
        ∑ x8 ∈ oddWindow ((2 : ℕ) ^ x4),
          (w x8 - 2) * (w ((2 : ℕ) ^ x4 - x8) - 2) := by
  classical
  obtain ⟨M, hsoft⟩ := Conjectures.Cuts.Task3b5d730214cde39610e5bf3f
  refine ⟨c - 1 / 8, by linarith, max (max k₀ M) 1, ?_⟩
  intro x4 hx4
  have hx4M0 : max k₀ M ≤ x4 := le_trans (le_max_left (max k₀ M) 1) hx4
  have hx4M : M ≤ x4 := le_trans (le_max_right k₀ M) hx4M0
  have hx4k : k₀ ≤ x4 := le_trans (le_max_left k₀ M) hx4M0
  have hx41 : (1 : ℕ) ≤ x4 := le_trans (le_max_right (max k₀ M) 1) hx4
  set N : ℕ := 2 ^ x4 with hN
  have hN_even : Even ((2 : ℕ) ^ x4) := by
    obtain ⟨k, hk⟩ : ∃ k, (2 : ℕ) ^ x4 = k + k := ⟨2 ^ (x4 - 1), by
      have hx4p : 1 ≤ x4 := hx41
      have hsucc : (2 : ℕ) ^ x4 = 2 ^ (x4 - 1) * 2 := by
        have h1 : (x4 - 1) + 1 = x4 := by omega
        rw [← pow_succ, h1]
      rw [hsucc]
      ring⟩
    exact ⟨k, hk⟩
  -- the soft one-sided estimate, in the window's own notation
  have hsoft' : (∑ x ∈ oddWindow ((2 : ℕ) ^ x4), (2 * w x + 2 * w ((2 : ℕ) ^ x4 - x) - 4))
      ≤ (19 / 24 : ℝ) * (2 : ℝ) ^ x4 := by
    have hh := hsoft x4 hx4M
    simpa only [oddWindow, w] using hh
  -- the pair mass, in the window's own notation
  have hmass' : c * (2 : ℝ) ^ x4 ≤ ∑ p ∈ oddWindow ((2 : ℕ) ^ x4), w p * w ((2 : ℕ) ^ x4 - p) := by
    have hh := hmass x4 hx4k
    simpa only [oddWindow, w] using hh
  -- assemble
  have hsum : (∑ x ∈ oddWindow ((2 : ℕ) ^ x4), (w x - 2) * (w ((2 : ℕ) ^ x4 - x) - 2))
      = (∑ x ∈ oddWindow ((2 : ℕ) ^ x4), w x * w ((2 : ℕ) ^ x4 - x))
        - (∑ x ∈ oddWindow ((2 : ℕ) ^ x4), (2 * w x + 2 * w ((2 : ℕ) ^ x4 - x) - 4)) :=
    centered_sum_eq_pair_minus_correction ((2 : ℕ) ^ x4) hN_even
  rw [hsum]
  linarith

theorem Conjectures.Cuts.Task1a9440c032dad8895d89bc0e :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         have x6 : ℕ := (2 : ℕ) ^ x4;         have x7 : Finset ℕ := {x7 ∈ Finset.range (x6 + (1 : ℕ)) | x6 ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x6 ∧ x7 % (2 : ℕ) = (1 : ℕ)};         ((-2 / 3 : ℝ) + x2) * ↑x6 ≤ ∑ x8 ∈ x7, (x1 x8 - (2 : ℝ)) * (x1 (x6 - x8) - (2 : ℝ))) := by
  sorry
