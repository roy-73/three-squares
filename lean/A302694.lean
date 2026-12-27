 /-
Author: Roy (a pseudonym), 27 December 2026.
Disclosure: this formalization was produced with substantial assistance from AI systems. The person behind the pseudonym directed the work and chose the problem, but has not independently verified every step; the claim of correctness rests on this Lean formalization itself.
-/

/-
OEIS A302694.  a(n) = least k such that A002828 (k*n) = 3.

Main theorem (n >= 1): a(n) ∈ {1,2,3,6} with the exact classification
  a(n) = 1 ↔ n is a sum of three squares but not of two
  a(n) = 2 ↔ n = 4^α(8β+7)
  a(n) = 3 ↔ n is a sum of two squares and 3n is a sum of three squares
  a(n) = 6 ↔ n = 4^α m with m odd, m ≡ 5 (mod 8), m a sum of two squares.

Legendre's three-square theorem is not in Mathlib; it is supplied here by the
vendored proof in `ThreeSquaresLib/` (J. P. Traverso Gianini, Apache-2.0, see
`ThreeSquaresLib/LICENSE`) and exposed as `legendre` below.  No hypothesis is
assumed: the whole file, Legendre included, is checked with no sorry and no
axioms beyond Lean's own.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic
import ThreeSquaresLib.Main

open Classical

namespace A302694

/-- `m` is a sum of two squares (zeros allowed). -/
def Two (m : ℕ) : Prop := ∃ x y : ℕ, x ^ 2 + y ^ 2 = m

/-- `m` is a sum of three squares (zeros allowed). -/
def Three (m : ℕ) : Prop := ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m

/-- `m = 4^α * (8*β+7)`, the form excluded by Legendre's theorem. -/
def IsSeven (m : ℕ) : Prop := ∃ α β : ℕ, m = 4 ^ α * (8 * β + 7)

/-- **Legendre's three-square theorem** (Gauss–Legendre), from the vendored proof:
`m` is a sum of three squares iff `m` is not of the form `4^α (8β+7)`. -/
theorem legendre (m : ℕ) : Three m ↔ ¬ IsSeven m := ThreeSquares.sum_three_sq_iff m

/-- A002828, the least number of squares summing to `m`.  Squares are nested in
two squares in three squares, so this `if`-chain is the least-number reading
(using Lagrange's four-square theorem for the value 4, which is never needed).
The value at `0` is `0`, as in OEIS: the empty sum of squares. -/
noncomputable def A002828 (m : ℕ) : ℕ :=
  if m = 0 then 0
  else if ∃ x : ℕ, x ^ 2 = m then 1 else if Two m then 2 else if Three m then 3 else 4

lemma A002828_zero : A002828 0 = 0 := by
  unfold A302694.A002828
  simp

/-- `A002828 m = 0` exactly at `m = 0`: the value `0` is the empty sum. -/
lemma A002828_eq_zero_iff {m : ℕ} : A002828 m = 0 ↔ m = 0 := by
  unfold A302694.A002828
  by_cases h0 : m = 0
  · subst h0
    simp
  · by_cases h1 : ∃ x : ℕ, x ^ 2 = m <;> by_cases h2 : Two m <;> by_cases h3 : Three m <;>
      simp [h0, h1, h2, h3]

lemma A002828_eq_three_iff {m : ℕ} : A002828 m = 3 ↔ Three m ∧ ¬ Two m := by
  unfold A302694.A002828
  by_cases h0 : m = 0
  · subst h0
    have h2 : Two 0 := ⟨0, 0, by norm_num⟩
    simp [h2]
  · by_cases h1 : ∃ x : ℕ, x ^ 2 = m
    · have h2 : Two m := by
        obtain ⟨x, hx⟩ := h1
        exact ⟨x, 0, by rw [hx]; ring⟩
      by_cases h3 : Three m <;> simp [h0, h1, h2, h3]
    · by_cases h2 : Two m <;> by_cases h3 : Three m <;> simp [h0, h1, h2, h3]

lemma A002828_eq_one {m : ℕ} :
    A002828 m = 1 ↔ m ≠ 0 ∧ ∃ x : ℕ, x ^ 2 = m := by
  unfold A302694.A002828
  by_cases h0 : m = 0
  · subst h0
    simp
  · by_cases h1 : ∃ x : ℕ, x ^ 2 = m <;> by_cases h2 : Two m <;> by_cases h3 : Three m <;>
      simp [h0, h1, h2, h3]

lemma A002828_le_two {m : ℕ} (h : Two m) : A002828 m ≤ 2 := by
  unfold A302694.A002828
  by_cases h0 : m = 0
  · subst h0
    simp
  · by_cases h1 : ∃ x : ℕ, x ^ 2 = m <;> simp [h0, h1, h]

lemma three_of_A002828_eq_three {m : ℕ} (h : A002828 m = 3) : Three m := by
  rw [A002828_eq_three_iff] at h
  exact h.1

lemma not_two_of_A002828_eq_three {m : ℕ} (h : A002828 m = 3) : ¬ Two m := by
  rw [A002828_eq_three_iff] at h
  exact h.2

lemma A002828_eq_three_of {m : ℕ} (h3 : Three m) (h2 : ¬ Two m) : A002828 m = 3 := by
  rw [A002828_eq_three_iff]
  exact ⟨h3, h2⟩

lemma two_two_mul {m : ℕ} (h : Two m) : Two (2 * m) := by
  obtain ⟨x, y, hxy⟩ := h
  rcases le_total y x with hle | hle
  · obtain ⟨k, rfl⟩ : ∃ k, x = y + k := ⟨x - y, by omega⟩
    exact ⟨y + k + y, k, by nlinarith [hxy]⟩
  · obtain ⟨k, rfl⟩ : ∃ k, y = x + k := ⟨y - x, by omega⟩
    exact ⟨x + k + x, k, by nlinarith [hxy]⟩

lemma two_four_mul {m : ℕ} (h : Two m) : Two (4 * m) := by
  obtain ⟨x, y, hxy⟩ := h
  exact ⟨2 * x, 2 * y, by nlinarith [hxy]⟩

lemma two_five_mul {m : ℕ} (h : Two m) : Two (5 * m) := by
  obtain ⟨x, y, hxy⟩ := h
  rcases le_total y x with hle | hle
  · obtain ⟨k, rfl⟩ : ∃ k, x = y + k := ⟨x - y, by omega⟩
    exact ⟨y + 2 * k, 3 * y + k, by nlinarith [hxy]⟩
  · obtain ⟨k, rfl⟩ : ∃ k, y = x + k := ⟨y - x, by omega⟩
    exact ⟨x + 2 * k, 3 * x + k, by nlinarith [hxy]⟩

lemma not_two_mod_four {m : ℕ} (hm : m % 4 = 3) : ¬ Two m := by
  obtain ⟨K, hK⟩ : ∃ K, m = 4 * K + 3 := ⟨m / 4, by omega⟩
  rintro ⟨x, y, hxy⟩
  rcases x.even_or_odd with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases y.even_or_odd with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have : m = 4 * (a ^ 2 + b ^ 2) := by nlinarith [hxy]
    omega
  · have : m = 4 * (a ^ 2 + b ^ 2 + b) + 1 := by nlinarith [hxy]
    omega
  · have : m = 4 * (a ^ 2 + a + b ^ 2) + 1 := by nlinarith [hxy]
    omega
  · have : m = 4 * (a ^ 2 + a + b ^ 2 + b) + 2 := by nlinarith [hxy]
    omega

lemma two_div_four {m : ℕ} (h : Two (4 * m)) : Two m := by
  obtain ⟨x, y, hxy⟩ := h
  rcases x.even_or_odd with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases y.even_or_odd with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨a, b, by nlinarith [hxy]⟩
  · exfalso
    have : 4 * m = 4 * (a ^ 2 + b ^ 2 + b) + 1 := by nlinarith [hxy]
    omega
  · exfalso
    have : 4 * m = 4 * (a ^ 2 + a + b ^ 2) + 1 := by nlinarith [hxy]
    omega
  · exfalso
    have : 4 * m = 4 * (a ^ 2 + a + b ^ 2 + b) + 2 := by nlinarith [hxy]
    omega

lemma two_dvd_sq_add_self (a : ℕ) : 2 ∣ a ^ 2 + a := by
  rcases a.even_or_odd with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact ⟨2 * c ^ 2 + c, by ring⟩
  · exact ⟨2 * c ^ 2 + 3 * c + 1, by ring⟩

lemma not_two_form : ∀ t β : ℕ, ¬ Two (2 ^ t * (8 * β + 7))
  | 0, β => fun h => not_two_mod_four (by omega) h
  | 1, β => by
      intro h
      obtain ⟨x, y, hxy⟩ := h
      have hm : 2 ^ 1 * (8 * β + 7) = 16 * β + 14 := by ring
      rw [hm] at hxy
      rcases x.even_or_odd with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases y.even_or_odd with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · have : 16 * β + 14 = 4 * (a ^ 2 + b ^ 2) := by nlinarith [hxy]
        omega
      · have : 16 * β + 14 = 4 * (a ^ 2 + b ^ 2 + b) + 1 := by nlinarith [hxy]
        omega
      · have : 16 * β + 14 = 4 * (a ^ 2 + a + b ^ 2) + 1 := by nlinarith [hxy]
        omega
      · have heq : a ^ 2 + a + b ^ 2 + b = 4 * β + 3 := by nlinarith [hxy]
        obtain ⟨u, hu⟩ := two_dvd_sq_add_self a
        obtain ⟨v, hv⟩ := two_dvd_sq_add_self b
        omega
  | (t + 2), β => by
      have hp : 2 ^ (t + 2) * (8 * β + 7) = 4 * (2 ^ t * (8 * β + 7)) := by
        rw [pow_add]; ring
      rw [hp]
      exact fun h => not_two_form t β (two_div_four h)

lemma two_pow_mul_odd_inj : ∀ {s t u v : ℕ}, Odd u → Odd v → 2 ^ s * u = 2 ^ t * v → s = t
  | 0, 0, _, _, _, _, _ => rfl
  | 0, (t + 1), u, v, hu, _, h => by
      obtain ⟨a, ha⟩ := hu
      have h' : u = 2 ^ (t + 1) * v := by simpa using h
      obtain ⟨k, hk⟩ : ∃ k, u = 2 * k := ⟨2 ^ t * v, by rw [h']; ring⟩
      omega
  | (s + 1), 0, u, v, _, hv, h => by
      obtain ⟨b, hb⟩ := hv
      have h' : v = 2 ^ (s + 1) * u := by simpa using h.symm
      obtain ⟨k, hk⟩ : ∃ k, v = 2 * k := ⟨2 ^ s * u, by rw [h']; ring⟩
      omega
  | (s + 1), (t + 1), u, v, hu, hv, h => by
      have h2 : 2 ^ s * u = 2 ^ t * v := by
        refine Nat.mul_left_cancel (by norm_num : 0 < 2) ?_
        calc 2 * (2 ^ s * u) = 2 ^ (s + 1) * u := by rw [pow_succ]; ring
          _ = 2 ^ (t + 1) * v := h
          _ = 2 * (2 ^ t * v) := by rw [pow_succ]; ring
      rw [two_pow_mul_odd_inj hu hv h2]

lemma not_isSeven_two_mul {n : ℕ} (h : IsSeven n) : ¬ IsSeven (2 * n) := by
  obtain ⟨α, β, hαβ⟩ := h
  rintro ⟨α', β', h'⟩
  have hodd1 : Odd (8 * β + 7) := ⟨4 * β + 3, by omega⟩
  have hodd2 : Odd (8 * β' + 7) := ⟨4 * β' + 3, by omega⟩
  have e1 : 2 ^ (2 * α + 1) * (8 * β + 7) = 2 * n := by
    rw [hαβ, pow_succ]
    have : (2 : ℕ) ^ (2 * α) = 4 ^ α := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [this]; ring
  have e2 : 2 ^ (2 * α') * (8 * β' + 7) = 2 * n := by
    rw [h']
    have : (2 : ℕ) ^ (2 * α') = 4 ^ α' := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [this]
  have := two_pow_mul_odd_inj hodd1 hodd2 (e1.trans e2.symm)
  omega

/-- `a n` is the least `k` with `A002828 (k*n) = 3` (OEIS A302694). -/
noncomputable def a (n : ℕ) : ℕ := if h : ∃ k, A002828 (k * n) = 3 then Nat.find h else 0

lemma a_eq_of {n k : ℕ} (hk : A002828 (k * n) = 3)
    (hlt : ∀ j, j < k → A002828 (j * n) ≠ 3) : a n = k := by
  have hex : ∃ j, A002828 (j * n) = 3 := ⟨k, hk⟩
  have hfind : a n = Nat.find hex := by unfold a; rw [dite_eq_left hex]
  rw [hfind]
  refine le_antisymm (Nat.find_min' hex hk) ?_
  by_contra hcon
  exact hlt _ (by omega) (Nat.find_spec hex)

lemma two_four_pow (α : ℕ) {m : ℕ} (h : Two m) : Two (4 ^ α * m) := by
  induction α with
  | zero => simpa using h
  | succ α ih =>
      have h1 : 4 ^ (α + 1) * m = 4 * (4 ^ α * m) := by rw [pow_succ]; ring
      rw [h1]
      exact two_four_mul ih

lemma two_div_four_pow (α : ℕ) {m : ℕ} (h : Two (4 ^ α * m)) : Two m := by
  induction α with
  | zero => simpa using h
  | succ α ih =>
      have h1 : 4 ^ (α + 1) * m = 4 * (4 ^ α * m) := by rw [pow_succ]; ring
      rw [h1] at h
      exact ih (two_div_four h)

lemma three_dvd_sq_add_sq {x y : ℕ} (h : 3 ∣ x ^ 2 + y ^ 2) : 3 ∣ x ∧ 3 ∣ y := by
  have key : ∀ p q : ZMod 3, p ^ 2 + q ^ 2 = 0 → p = 0 ∧ q = 0 := by decide
  have h3 : ((x : ZMod 3)) ^ 2 + ((y : ZMod 3)) ^ 2 = 0 := by
    have hz : ((x ^ 2 + y ^ 2 : ℕ) : ZMod 3) = 0 := by
      obtain ⟨k, hk⟩ := h
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((x ^ 2 + y ^ 2 : ℕ) : ℤ) 3).2
        ⟨k, by push_cast [hk]; ring⟩
    push_cast at hz ⊢
    exact hz
  obtain ⟨hx, hy⟩ := key _ _ h3
  refine ⟨Int.natCast_dvd_natCast.1 ?_, Int.natCast_dvd_natCast.1 ?_⟩
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x : ℤ) 3).1 (by simpa using hx)
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd (y : ℤ) 3).1 (by simpa using hy)

lemma not_two_three_mul {n : ℕ} (hn : 0 < n) : Two n → ¬ Two (3 * n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h2 h3
    obtain ⟨x, y, hxy⟩ := h3
    have hd : 3 ∣ x ^ 2 + y ^ 2 := ⟨n, hxy⟩
    obtain ⟨hx3, hy3⟩ := three_dvd_sq_add_sq hd
    obtain ⟨x', rfl⟩ := hx3
    obtain ⟨y', rfl⟩ := hy3
    have hn' : n = 3 * (x' ^ 2 + y' ^ 2) := by nlinarith [hxy]
    have hlt : x' ^ 2 + y' ^ 2 < n := by nlinarith [hn']
    have h2' : Two (x' ^ 2 + y' ^ 2) := ⟨x', y', rfl⟩
    have hpos : 0 < x' ^ 2 + y' ^ 2 := by nlinarith [hn', hn]
    exact ih _ hlt hpos h2' (by rw [← hn']; exact h2)

lemma four_pow_eq (α : ℕ) : 4 ^ α = 2 ^ (2 * α) := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]

lemma four_pow_mul_form (α β : ℕ) :
    4 ^ α * (16 * β + 14) = 2 ^ (2 * α + 1) * (8 * β + 7) := by
  rw [four_pow_eq α, pow_succ]; ring

lemma not_two_four_pow_form (α β : ℕ) : ¬ Two (4 ^ α * (16 * β + 14)) := by
  rw [four_pow_mul_form]
  exact not_two_form (2 * α + 1) β

lemma a_eq_one {n : ℕ} (h3 : Three n) (h2 : ¬ Two n) : a n = 1 := by
  refine a_eq_of (k := 1) (by simpa using A002828_eq_three_of h3 h2) ?_
  intro j hj hc
  have hj0 : j = 0 := by omega
  subst hj0
  have h0 : A002828 (0 * n) = 0 := by rw [Nat.zero_mul, A002828_zero]
  omega

lemma A002828_two_mul {n : ℕ} (h3 : ¬ Three n) : A002828 (2 * n) = 3 := by
  have h7 : IsSeven n := by
    by_contra hc
    exact h3 ((legendre n).2 hc)
  have hthree : Three (2 * n) := (legendre (2 * n)).2 (not_isSeven_two_mul h7)
  have hntwo : ¬ Two (2 * n) := by
    obtain ⟨α, β, hαβ⟩ := h7
    have he : 2 * n = 4 ^ α * (16 * β + 14) := by rw [hαβ]; ring
    rw [he]
    exact not_two_four_pow_form α β
  exact A002828_eq_three_of hthree hntwo

lemma a_eq_two {n : ℕ} (h3 : ¬ Three n) : a n = 2 := by
  refine a_eq_of (k := 2) (A002828_two_mul h3) ?_
  intro j hj hc
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · have h0 : A002828 (0 * n) = 0 := by rw [Nat.zero_mul, A002828_zero]
    omega
  · have h1 : A002828 (1 * n) = A002828 n := by rw [one_mul]
    exact h3 (three_of_A002828_eq_three (by rw [← h1]; exact hc))

lemma a_eq_three {n : ℕ} (hn : 0 < n) (h2 : Two n) (h3 : Three (3 * n)) : a n = 3 := by
  refine a_eq_of (k := 3) (A002828_eq_three_of h3 (not_two_three_mul hn h2)) ?_
  intro j hj hc
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj' with rfl | rfl | rfl
  · have h0 : A002828 (0 * n) = 0 := by rw [Nat.zero_mul, A002828_zero]
    omega
  · have hle := A002828_le_two (m := 1 * n) (by simpa using h2)
    omega
  · have hle := A002828_le_two (m := 2 * n) (by simpa using two_two_mul h2)
    omega

lemma A002828_six_mul {n : ℕ} (h3 : ¬ Three (3 * n)) : A002828 (6 * n) = 3 := by
  have h7 : IsSeven (3 * n) := by
    by_contra hc
    exact h3 ((legendre (3 * n)).2 hc)
  have h76 : ¬ IsSeven (6 * n) := by
    have h := not_isSeven_two_mul h7
    convert h using 2
    ring
  have hthree : Three (6 * n) := (legendre (6 * n)).2 h76
  have hntwo : ¬ Two (6 * n) := by
    obtain ⟨α, β, hαβ⟩ := h7
    have he : 6 * n = 4 ^ α * (16 * β + 14) := by
      rw [show 6 * n = 2 * (3 * n) by ring, hαβ]; ring
    rw [he]
    exact not_two_four_pow_form α β
  exact A002828_eq_three_of hthree hntwo

lemma a_eq_six {n : ℕ}
    (h2 : Two n) (h3 : ¬ Three (3 * n)) : a n = 6 := by
  refine a_eq_of (k := 6) (A002828_six_mul h3) ?_
  intro j hj hc
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 : A002828 (0 * n) = 0 := by rw [Nat.zero_mul, A002828_zero]
    omega
  · have hle := A002828_le_two (m := 1 * n) (by simpa using h2)
    omega
  · have hle := A002828_le_two (m := 2 * n) (by simpa using two_two_mul h2)
    omega
  · exact h3 (three_of_A002828_eq_three (by simpa using hc))
  · have hle := A002828_le_two (m := 4 * n) (by simpa using two_four_mul h2)
    omega
  · have hle := A002828_le_two (m := 5 * n) (by simpa using two_five_mul h2)
    omega

lemma a_eq_one_or_two {n : ℕ} (h2 : ¬ Two n) : a n = 1 ∨ a n = 2 := by
  by_cases h3 : Three n
  · exact Or.inl (a_eq_one h3 h2)
  · exact Or.inr (a_eq_two h3)

/-- Main theorem: for `n ≥ 1`, `a n ∈ {1,2,3,6}` with the exact classification.
Legendre's three-square theorem is proved, not assumed (see `legendre`). -/
theorem main (n : ℕ) (hn : 0 < n) :
    (a n = 1 ↔ Three n ∧ ¬ Two n) ∧
    (a n = 2 ↔ IsSeven n) ∧
    (a n = 3 ↔ Two n ∧ Three (3 * n)) ∧
    (a n = 6 ↔ Two n ∧ ¬ Three (3 * n)) := by
  have hex : ∃ k, A002828 (k * n) = 3 := by
    by_cases h2 : Two n
    · by_cases h3 : Three (3 * n)
      · exact ⟨3, A002828_eq_three_of h3 (not_two_three_mul hn h2)⟩
      · exact ⟨6, A002828_six_mul h3⟩
    · by_cases h3 : Three n
      · exact ⟨1, by simpa using A002828_eq_three_of h3 h2⟩
      · exact ⟨2, A002828_two_mul h3⟩
  have hspec : A002828 (a n * n) = 3 := by
    unfold a; rw [dite_eq_left hex]; exact Nat.find_spec hex
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have h' : A002828 n = 3 := by rw [h] at hspec; simpa using hspec
      exact ⟨three_of_A002828_eq_three h', not_two_of_A002828_eq_three h'⟩
    · rintro ⟨h3, h2⟩
      exact a_eq_one h3 h2
  · constructor
    · intro h
      have h' : A002828 (2 * n) = 3 := by rw [h] at hspec; simpa using hspec
      have hntwo2 : ¬ Two (2 * n) := not_two_of_A002828_eq_three h'
      have h2n : ¬ Two n := fun htwo => hntwo2 (two_two_mul htwo)
      by_contra hc
      have h3 : Three n := (legendre n).2 hc
      have h1 := a_eq_one h3 h2n
      omega
    · intro h7
      exact a_eq_two (fun h3 => (legendre n).1 h3 h7)
  · constructor
    · intro h
      have h' : A002828 (3 * n) = 3 := by rw [h] at hspec; simpa using hspec
      refine ⟨?_, three_of_A002828_eq_three h'⟩
      by_contra htwo
      rcases a_eq_one_or_two htwo with h1 | h2 <;> omega
    · rintro ⟨h2, h3⟩
      exact a_eq_three hn h2 h3
  · constructor
    · intro h
      have htwo : Two n := by
        by_contra h2n
        rcases a_eq_one_or_two h2n with h1 | h2 <;> omega
      refine ⟨htwo, ?_⟩
      intro h3
      have := a_eq_three hn htwo h3
      omega
    · rintro ⟨h2, h3⟩
      exact a_eq_six h2 h3

/-- `a n ∈ {1,2,3,6}`: the conjecture `a(n) ≤ 6` of OEIS A302694. This lemma is
membership only. That each of the four values is actually taken is `a_range`
below, so `a_mem` and `a_range` together pin the value set to exactly
`{1,2,3,6}`; neither statement alone does. -/
theorem a_mem (n : ℕ) (hn : 0 < n) :
    a n = 1 ∨ a n = 2 ∨ a n = 3 ∨ a n = 6 := by
  by_cases h2 : Two n
  · by_cases h3 : Three (3 * n)
    · exact Or.inr (Or.inr (Or.inl (a_eq_three hn h2 h3)))
    · exact Or.inr (Or.inr (Or.inr (a_eq_six h2 h3)))
  · rcases a_eq_one_or_two h2 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- The four values are attained: `a 3 = 1`, `a 7 = 2`, `a 1 = 3`, `a 5 = 6` - the four
examples of the paper. With `a_mem` this shows the value set is exactly `{1,2,3,6}`. -/
theorem a_range : a 3 = 1 ∧ a 7 = 2 ∧ a 1 = 3 ∧ a 5 = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact a_eq_one ⟨1, 1, 1, by norm_num⟩ (not_two_mod_four (by norm_num))
  · exact a_eq_two (fun h3 => (legendre 7).1 h3 ⟨0, 0, by norm_num⟩)
  · exact a_eq_three (by norm_num) ⟨1, 0, by norm_num⟩ ⟨1, 1, 1, by norm_num⟩
  · exact a_eq_six ⟨2, 1, by norm_num⟩ (fun h3 => (legendre 15).1 h3 ⟨0, 1, by norm_num⟩)

/-- The `a(n) = 6` case in the form `n = 4^α m`, `m` odd, `m ≡ 5 (mod 8)`, `m` a sum of
two squares. -/
theorem six_form (n : ℕ) :
    (Two n ∧ ¬ Three (3 * n)) ↔ ∃ α m : ℕ, n = 4 ^ α * m ∧ Odd m ∧ m % 8 = 5 ∧ Two m := by
  constructor
  · rintro ⟨h2, h3⟩
    have h7 : IsSeven (3 * n) := by
      by_contra hc; exact h3 ((legendre (3 * n)).2 hc)
    obtain ⟨α, β, hαβ⟩ := h7
    have hcop : Nat.Coprime 3 (4 ^ α) := Nat.Coprime.pow_right α (by decide)
    have h3dvd : 3 ∣ 8 * β + 7 := hcop.dvd_of_dvd_mul_left (by rw [← hαβ]; exact dvd_mul_right 3 n)
    obtain ⟨m, hm⟩ := h3dvd
    have hn : n = 4 ^ α * m := by nlinarith [hαβ, hm]
    have hodd : Odd m := by
      have : m % 2 = 1 := by omega
      exact ⟨m / 2, by omega⟩
    have hm8 : m % 8 = 5 := by omega
    exact ⟨α, m, hn, hodd, hm8, by rw [hn] at h2; exact two_div_four_pow α h2⟩
  · rintro ⟨α, m, rfl, _hodd, hm8, h2⟩
    refine ⟨two_four_pow α h2, ?_⟩
    obtain ⟨β, hβ⟩ : ∃ β, 3 * m = 8 * β + 7 := by
      have hm' : m = 8 * (m / 8) + 5 := by omega
      exact ⟨3 * (m / 8) + 1, by omega⟩
    have his : IsSeven (3 * (4 ^ α * m)) := ⟨α, β, by rw [← hβ]; ring⟩
    exact fun hthree => ((legendre (3 * (4 ^ α * m))).1 hthree) his

/-- The `a(n) = 6` case in closed form: `n = 4^α m` with `m` odd, `m ≡ 5 (mod 8)`
and `m` a sum of two squares. -/
theorem a_eq_six_iff (n : ℕ) (hn : 0 < n) :
    a n = 6 ↔ ∃ α m : ℕ, n = 4 ^ α * m ∧ Odd m ∧ m % 8 = 5 ∧ Two m :=
  (main n hn).2.2.2.trans (six_form n)

end A302694

/-! ### Axiom audit

The six main results depend only on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`); in particular there is no `sorry` anywhere in
the development. -/

#print axioms A302694.main
#print axioms A302694.a_mem
#print axioms A302694.a_range
#print axioms A302694.six_form
#print axioms A302694.a_eq_six_iff
#print axioms A302694.legendre

