/-
Game G — classification of the losing positions.

Game G: a position is an integer n ≥ 1; a move goes from n to n - d or n - 2d, where
d ∣ n, 1 < d < n, and the result is ≥ 1; a player with no move loses.

Source of the mathematics: note 23-game-G-proved.md (Claude, autonomous session).
Formalisation: Claude.
-/
import Mathlib

namespace GameG

/-- Losing positions of the normal-play game on `ℕ` with move relation `M`
(only moves to strictly smaller positions count). -/
def Lose (M : ℕ → ℕ → Prop) : ℕ → Prop :=
  (wellFounded_lt (α := ℕ)).fix fun n ih => ∀ m (h : m < n), M n m → ¬ ih m h

theorem lose_iff (M : ℕ → ℕ → Prop) (n : ℕ) :
    Lose M n ↔ ∀ m < n, M n m → ¬ Lose M m := by
  unfold Lose
  rw [WellFounded.fix_eq]

/-- A move of game G from `n` to `m`. -/
def GMove (n m : ℕ) : Prop :=
  ∃ d, d ∣ n ∧ 1 < d ∧ d < n ∧ 0 < m ∧ (m + d = n ∨ m + 2 * d = n)

/-- Losing positions of game G. -/
def GLose : ℕ → Prop := Lose GMove

/-- The exceptional winning positions in the class 4 mod 6. -/
def Excl (n : ℕ) : Prop := n = 4 ∨ n = 16 ∨ ∃ p, p.Prime ∧ p % 6 = 5 ∧ n = 2 * p

/-- The losing powers of 3 other than 3 itself. -/
def Pow3L (n : ℕ) : Prop := ∃ a, 4 ≤ a ∧ Even a ∧ n = 3 ^ a

/-- The claimed set of losing positions (note 23, lines 5–9). -/
def LG (n : ℕ) : Prop :=
  n % 6 = 1 ∨ (n % 6 = 5 ∧ n.Prime) ∨ (n % 6 = 4 ∧ ¬ Excl n) ∨
  n = 2 ∨ n = 3 ∨ n = 8 ∨ n = 18 ∨ Pow3L n

/-! ### Arithmetic helpers -/

theorem pow3_mod6 (a : ℕ) (ha : 1 ≤ a) : 3 ^ a % 6 = 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  induction k with
  | zero => norm_num
  | succ k ih =>
    have := ih (by omega)
    rw [pow_succ]
    omega

theorem Pow3L.mod6 {n : ℕ} (h : Pow3L n) : n % 6 = 3 := by
  obtain ⟨a, ha, -, rfl⟩ := h
  exact pow3_mod6 a (by omega)

theorem Pow3L.ge {n : ℕ} (h : Pow3L n) : 81 ≤ n := by
  obtain ⟨a, ha, -, rfl⟩ := h
  calc 81 = 3 ^ 4 := by norm_num
    _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha

theorem res1 {d e : ℕ} (h : (d * e) % 6 = 1) :
    (d % 6 = 1 ∧ e % 6 = 1) ∨ (d % 6 = 5 ∧ e % 6 = 5) := by
  rw [Nat.mul_mod] at h
  have hd := Nat.mod_lt d (show 0 < 6 by norm_num)
  have he := Nat.mod_lt e (show 0 < 6 by norm_num)
  generalize d % 6 = a at *
  generalize e % 6 = b at *
  interval_cases a <;> interval_cases b <;> simp_all

theorem res5 {d e : ℕ} (h : (d * e) % 6 = 5) :
    (d % 6 = 1 ∧ e % 6 = 5) ∨ (d % 6 = 5 ∧ e % 6 = 1) := by
  rw [Nat.mul_mod] at h
  have hd := Nat.mod_lt d (show 0 < 6 by norm_num)
  have he := Nat.mod_lt e (show 0 < 6 by norm_num)
  generalize d % 6 = a at *
  generalize e % 6 = b at *
  interval_cases a <;> interval_cases b <;> simp_all

theorem res4 {d e : ℕ} (h : (d * e) % 6 = 4) :
    (d % 6 = 1 ∧ e % 6 = 4) ∨ (d % 6 = 2 ∧ e % 6 = 2) ∨ (d % 6 = 2 ∧ e % 6 = 5) ∨
    (d % 6 = 4 ∧ e % 6 = 1) ∨ (d % 6 = 4 ∧ e % 6 = 4) ∨ (d % 6 = 5 ∧ e % 6 = 2) := by
  rw [Nat.mul_mod] at h
  have hd := Nat.mod_lt d (show 0 < 6 by norm_num)
  have he := Nat.mod_lt e (show 0 < 6 by norm_num)
  generalize d % 6 = a at *
  generalize e % 6 = b at *
  interval_cases a <;> interval_cases b <;> simp_all

theorem dvd_of_add {d e m k : ℕ} (h : m + k * d = d * e) : d ∣ m := by
  have h1 : d ∣ m + k * d := ⟨e, h⟩
  exact (Nat.dvd_add_left (dvd_mul_left d k)).1 h1

/-! ### The claimed set, class by class -/

theorem lg_mod0 {n : ℕ} (h : n % 6 = 0) : LG n ↔ n = 18 := by
  unfold LG
  constructor
  · rintro (h1 | ⟨h1, -⟩ | ⟨h1, -⟩ | h1 | h1 | h1 | h1 | h1)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact h1
    · have := h1.mod6; omega
  · intro h1; simp [h1]

theorem lg_mod1 {n : ℕ} (h : n % 6 = 1) : LG n := Or.inl h

theorem lg_mod2 {n : ℕ} (h : n % 6 = 2) : LG n ↔ n = 2 ∨ n = 8 := by
  unfold LG
  constructor
  · rintro (h1 | ⟨h1, -⟩ | ⟨h1, -⟩ | h1 | h1 | h1 | h1 | h1)
    · omega
    · omega
    · omega
    · exact Or.inl h1
    · omega
    · exact Or.inr h1
    · omega
    · have := h1.mod6; omega
  · rintro (h1 | h1) <;> simp [h1]

theorem lg_mod3 {n : ℕ} (h : n % 6 = 3) : LG n ↔ n = 3 ∨ Pow3L n := by
  unfold LG
  constructor
  · rintro (h1 | ⟨h1, -⟩ | ⟨h1, -⟩ | h1 | h1 | h1 | h1 | h1)
    · omega
    · omega
    · omega
    · omega
    · exact Or.inl h1
    · omega
    · omega
    · exact Or.inr h1
  · rintro (h1 | h1)
    · simp [h1]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))))

theorem lg_mod4 {n : ℕ} (h : n % 6 = 4) : LG n ↔ ¬ Excl n := by
  unfold LG
  constructor
  · rintro (h1 | ⟨h1, -⟩ | ⟨-, h1⟩ | h1 | h1 | h1 | h1 | h1)
    · omega
    · omega
    · exact h1
    · omega
    · omega
    · omega
    · omega
    · have := h1.mod6; omega
  · intro h1; exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))

theorem lg_mod5 {n : ℕ} (h : n % 6 = 5) : LG n ↔ n.Prime := by
  unfold LG
  constructor
  · rintro (h1 | ⟨-, h1⟩ | ⟨h1, -⟩ | h1 | h1 | h1 | h1 | h1)
    · omega
    · exact h1
    · omega
    · omega
    · omega
    · omega
    · omega
    · have := h1.mod6; omega
  · intro h1; exact Or.inr (Or.inl ⟨h, h1⟩)

theorem res3 {d e : ℕ} (h : (d * e) % 6 = 3) :
    (d % 6 = 1 ∧ e % 6 = 3) ∨ (d % 6 = 3 ∧ e % 6 = 1) ∨ (d % 6 = 3 ∧ e % 6 = 3) ∨
    (d % 6 = 3 ∧ e % 6 = 5) ∨ (d % 6 = 5 ∧ e % 6 = 3) := by
  rw [Nat.mul_mod] at h
  have hd := Nat.mod_lt d (show 0 < 6 by norm_num)
  have he := Nat.mod_lt e (show 0 < 6 by norm_num)
  generalize d % 6 = a at *
  generalize e % 6 = b at *
  interval_cases a <;> interval_cases b <;> simp_all

/-- A divisor `d > 1` with `d % 6 ≠ 3` does not divide a power of 3. -/
theorem not_dvd_pow3 {d a : ℕ} (hd1 : 1 < d) (hd3 : d % 6 ≠ 3) : ¬ d ∣ 3 ^ a := by
  intro hdv
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hdv
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp at hd1
  · exact hd3 (pow3_mod6 j hj)

theorem lg_two : LG 2 := by unfold LG; simp
theorem lg_three : LG 3 := by unfold LG; simp
theorem lg_eight : LG 8 := by unfold LG; simp
theorem lg_eighteen : LG 18 := by unfold LG; simp

/-! ### Positions in the claimed set: every move leaves the set -/

theorem key1 {n : ℕ} (hn : n % 6 = 1) : ∀ m, GMove n m → ¬ LG m := by
  rintro m ⟨d, ⟨e, rfl⟩, hd1, hdn, hm, h⟩
  rcases res1 hn with ⟨hd, he⟩ | ⟨hd, he⟩
  · rcases h with h | h
    · have hm6 : m % 6 = 0 := by omega
      rw [lg_mod0 hm6]
      rintro rfl
      have hdv : d ∣ 18 := dvd_of_add (k := 1) (by simpa using h)
      have hle : d ≤ 18 := Nat.le_of_dvd (by norm_num) hdv
      interval_cases d <;> omega
    · have hm6 : m % 6 = 5 := by omega
      rw [lg_mod5 hm6]
      have he5 : 5 ≤ e := by
        by_contra hlt
        have : e = 1 := by omega
        subst this; omega
      have hme : m = d * (e - 2) := by rw [Nat.mul_sub]; omega
      rw [hme]
      exact Nat.not_prime_mul (by omega) (by omega)
  · rcases h with h | h
    · have hm6 : m % 6 = 2 := by omega
      rw [lg_mod2 hm6]
      have hdv : d ∣ m := dvd_of_add (k := 1) (by simpa using h)
      rintro (rfl | rfl)
      · have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hdv
        omega
      · have hle : d ≤ 8 := Nat.le_of_dvd (by norm_num) hdv
        interval_cases d <;> omega
    · have hm6 : m % 6 = 3 := by omega
      rw [lg_mod3 hm6]
      have hdv : d ∣ m := dvd_of_add (k := 2) h
      rintro (rfl | ⟨a, -, -, rfl⟩)
      · have hle : d ≤ 3 := Nat.le_of_dvd (by norm_num) hdv
        omega
      · exact not_dvd_pow3 hd1 (by omega) hdv

theorem key_prime {n : ℕ} (hp : n.Prime) : ∀ m, GMove n m → ¬ LG m := by
  rintro m ⟨d, hd, hd1, hdn, -, -⟩
  rcases (Nat.dvd_prime hp).1 hd with rfl | rfl <;> omega

theorem key4a {n : ℕ} (hn : n % 6 = 4) (hx : ¬ Excl n) : ∀ m, GMove n m → ¬ LG m := by
  rintro m ⟨d, ⟨e, rfl⟩, hd1, hdn, hm, h⟩
  rcases res4 hn with ⟨hd, he⟩ | ⟨hd, he⟩ | ⟨hd, he⟩ | ⟨hd, he⟩ | ⟨hd, he⟩ | ⟨hd, he⟩
  · -- d ≡ 1, e ≡ 4
    rcases h with h | h
    · have hm6 : m % 6 = 3 := by omega
      rw [lg_mod3 hm6]
      have hdv : d ∣ m := dvd_of_add (k := 1) (by simpa using h)
      rintro (rfl | ⟨a, -, -, rfl⟩)
      · have hle : d ≤ 3 := Nat.le_of_dvd (by norm_num) hdv
        omega
      · exact not_dvd_pow3 hd1 (by omega) hdv
    · have hm6 : m % 6 = 2 := by omega
      rw [lg_mod2 hm6]
      have hdv : d ∣ m := dvd_of_add (k := 2) h
      rintro (rfl | rfl)
      · have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hdv
        omega
      · have hle : d ≤ 8 := Nat.le_of_dvd (by norm_num) hdv
        interval_cases d <;> omega
  · -- d ≡ 2, e ≡ 2
    rcases h with h | h
    · have hm6 : m % 6 = 2 := by omega
      rw [lg_mod2 hm6]
      have hdv : d ∣ m := dvd_of_add (k := 1) (by simpa using h)
      rintro (rfl | rfl)
      · have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hdv
        have hd2 : d = 2 := by omega
        subst hd2
        have he2 : e = 2 := by omega
        subst he2
        exact hx (Or.inl (by norm_num))
      · have hle : d ≤ 8 := Nat.le_of_dvd (by norm_num) hdv
        have hd2 : d = 2 ∨ d = 8 := by interval_cases d <;> omega
        rcases hd2 with rfl | rfl
        · omega
        · have he2 : e = 2 := by omega
          subst he2
          exact hx (Or.inr (Or.inl (by norm_num)))
    · have hm6 : m % 6 = 0 := by omega
      rw [lg_mod0 hm6]
      have hdv : d ∣ m := dvd_of_add (k := 2) h
      rintro rfl
      have hle : d ≤ 18 := Nat.le_of_dvd (by norm_num) hdv
      have hd2 : d = 2 := by interval_cases d <;> omega
      subst hd2
      omega
  · -- d ≡ 2, e ≡ 5
    rcases h with h | h
    · have hm6 : m % 6 = 2 := by omega
      rw [lg_mod2 hm6]
      have hdv : d ∣ m := dvd_of_add (k := 1) (by simpa using h)
      rintro (rfl | rfl)
      · have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hdv
        have hd2 : d = 2 := by omega
        subst hd2
        omega
      · have hle : d ≤ 8 := Nat.le_of_dvd (by norm_num) hdv
        have hd2 : d = 2 ∨ d = 8 := by interval_cases d <;> omega
        rcases hd2 with rfl | rfl
        · have he5 : e = 5 := by omega
          subst he5
          exact hx (Or.inr (Or.inr ⟨5, by norm_num, by norm_num, by norm_num⟩))
        · omega
    · have hm6 : m % 6 = 0 := by omega
      rw [lg_mod0 hm6]
      have hdv : d ∣ m := dvd_of_add (k := 2) h
      rintro rfl
      have hle : d ≤ 18 := Nat.le_of_dvd (by norm_num) hdv
      have hd2 : d = 2 := by interval_cases d <;> omega
      subst hd2
      have he11 : e = 11 := by omega
      subst he11
      exact hx (Or.inr (Or.inr ⟨11, by norm_num, by norm_num, by norm_num⟩))
  · -- d ≡ 4, e ≡ 1
    rcases h with h | h
    · have hm6 : m % 6 = 0 := by omega
      rw [lg_mod0 hm6]
      have hdv : d ∣ m := dvd_of_add (k := 1) (by simpa using h)
      rintro rfl
      have hle : d ≤ 18 := Nat.le_of_dvd (by norm_num) hdv
      interval_cases d <;> omega
    · have hm6 : m % 6 = 2 := by omega
      rw [lg_mod2 hm6]
      have hdv : d ∣ m := dvd_of_add (k := 2) h
      rintro (rfl | rfl)
      · have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hdv
        omega
      · have hle : d ≤ 8 := Nat.le_of_dvd (by norm_num) hdv
        have hd4 : d = 4 := by interval_cases d <;> omega
        subst hd4
        omega
  · -- d ≡ 4, e ≡ 4
    rcases h with h | h
    · have hm6 : m % 6 = 0 := by omega
      rw [lg_mod0 hm6]
      have hdv : d ∣ m := dvd_of_add (k := 1) (by simpa using h)
      rintro rfl
      have hle : d ≤ 18 := Nat.le_of_dvd (by norm_num) hdv
      interval_cases d <;> omega
    · have hm6 : m % 6 = 2 := by omega
      rw [lg_mod2 hm6]
      have hdv : d ∣ m := dvd_of_add (k := 2) h
      rintro (rfl | rfl)
      · have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hdv
        omega
      · have hle : d ≤ 8 := Nat.le_of_dvd (by norm_num) hdv
        have hd4 : d = 4 := by interval_cases d <;> omega
        subst hd4
        have he4 : e = 4 := by omega
        subst he4
        exact hx (Or.inr (Or.inl (by norm_num)))
  · -- d ≡ 5, e ≡ 2
    rcases h with h | h
    · have hm6 : m % 6 = 5 := by omega
      rw [lg_mod5 hm6]
      rcases (by omega : e = 2 ∨ 8 ≤ e) with rfl | he8
      · have hmd : m = d := by omega
        subst hmd
        intro hp
        exact hx (Or.inr (Or.inr ⟨m, hp, hd, by ring⟩))
      · have hme : m = d * (e - 1) := by rw [Nat.mul_sub]; omega
        rw [hme]
        exact Nat.not_prime_mul (by omega) (by omega)
    · have hm6 : m % 6 = 0 := by omega
      rw [lg_mod0 hm6]
      have hdv : d ∣ m := dvd_of_add (k := 2) h
      rintro rfl
      have hle : d ≤ 18 := Nat.le_of_dvd (by norm_num) hdv
      interval_cases d <;> omega

theorem key_two : ∀ m, GMove 2 m → ¬ LG m := by
  rintro m ⟨d, -, hd1, hdn, -, -⟩
  omega

theorem key_three : ∀ m, GMove 3 m → ¬ LG m := by
  rintro m ⟨d, hd, hd1, hdn, -, -⟩
  interval_cases d
  omega

theorem key_eight : ∀ m, GMove 8 m → ¬ LG m := by
  rintro m ⟨d, hd, hd1, hdn, hm, h⟩
  have hm' : m = 4 ∨ m = 6 := by interval_cases d <;> omega
  rcases hm' with rfl | rfl
  · rw [lg_mod4 (by norm_num)]; exact not_not.2 (Or.inl rfl)
  · rw [lg_mod0 (by norm_num)]; norm_num

theorem key_eighteen : ∀ m, GMove 18 m → ¬ LG m := by
  rintro m ⟨d, hd, hd1, hdn, hm, h⟩
  have hm' : m = 16 ∨ m = 15 ∨ m = 12 ∨ m = 9 ∨ m = 14 ∨ m = 6 := by
    interval_cases d <;> omega
  rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [lg_mod4 (by norm_num)]; exact not_not.2 (Or.inr (Or.inl rfl))
  · rw [lg_mod3 (by norm_num)]
    rintro (h' | h')
    · omega
    · have := h'.ge; omega
  · rw [lg_mod0 (by norm_num)]; norm_num
  · rw [lg_mod3 (by norm_num)]
    rintro (h' | h')
    · omega
    · have := h'.ge; omega
  · rw [lg_mod2 (by norm_num)]; norm_num
  · rw [lg_mod0 (by norm_num)]; norm_num

theorem key_pow3 {n : ℕ} (hn : Pow3L n) : ∀ m, GMove n m → ¬ LG m := by
  obtain ⟨a, ha4, haev, rfl⟩ := hn
  rintro m ⟨d, hd, hd1, hdn, hm, h⟩
  obtain ⟨i, hia, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hd
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | h'
    · simp at hd1
    · exact h'
  have hia' : i < a := by
    rcases Nat.lt_or_ge i a with h' | h'
    · exact h'
    · have : i = a := le_antisymm hia h'
      subst this; omega
  -- a = N + 2 with N ≥ 2
  obtain ⟨N, rfl⟩ : ∃ N, a = N + 2 := ⟨a - 2, by omega⟩
  have hN : (3 : ℕ) ^ (N + 2) = 3 ^ N * 3 * 3 := by rw [pow_succ, pow_succ]
  have hi : (3 : ℕ) ^ i ≤ 3 ^ N * 3 := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h9 : 9 ≤ (3 : ℕ) ^ N := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ha6 := pow3_mod6 (N + 2) (by omega)
  have hi6 := pow3_mod6 i hi1
  rcases h with h | h
  · have hm6 : m % 6 = 0 := by omega
    rw [lg_mod0 hm6]
    rintro rfl
    omega
  · have hm6 : m % 6 = 3 := by omega
    rw [lg_mod3 hm6]
    rintro (rfl | ⟨e, he4, heev, rfl⟩)
    · omega
    · -- 3^e + 2*3^i = 3^(N+2), e and N+2 even, so e ≤ N
      have hlt : (3 : ℕ) ^ e < 3 ^ (N + 2) := by
        have : 0 < (3 : ℕ) ^ i := by positivity
        omega
      have helt : e < N + 2 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hlt
      have heN : e ≤ N := by
        obtain ⟨u, hu⟩ := heev
        obtain ⟨v, hv⟩ := haev
        omega
      have he' : (3 : ℕ) ^ e ≤ 3 ^ N := Nat.pow_le_pow_right (by norm_num) heN
      omega

/-! ### Positions outside the claimed set: some move enters the set -/

theorem exists_prime_factor_mod5 : ∀ n, n % 6 = 5 → ∃ p, p.Prime ∧ p ∣ n ∧ p % 6 = 5 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨p, hp, ⟨e, rfl⟩⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    rcases res5 hn with ⟨hp6, he6⟩ | ⟨hp6, he6⟩
    · have hlt : e < p * e := by
        have := hp.two_le
        have : 0 < e := by omega
        nlinarith
      obtain ⟨q, hq, hqe, hq6⟩ := ih e hlt he6
      exact ⟨q, hq, Dvd.dvd.mul_left hqe p, hq6⟩
    · exact ⟨p, hp, dvd_mul_right p e, hp6⟩

theorem key5b {n : ℕ} (hn : n % 6 = 5) (hnp : ¬ n.Prime) : ∃ m, GMove n m ∧ LG m := by
  obtain ⟨p, hp, ⟨e, rfl⟩, hp6⟩ := exists_prime_factor_mod5 n hn
  rcases res5 hn with ⟨h1, _⟩ | ⟨_, he6⟩
  · omega
  · have he7 : 7 ≤ e := by
      by_contra hlt
      have : e = 1 := by omega
      subst this
      rw [mul_one] at hnp
      exact hnp hp
    have h7 : 7 * p ≤ p * e := by nlinarith
    have hp2 := hp.two_le
    exact ⟨p * e - 2 * p, ⟨p, dvd_mul_right p e, hp.one_lt, by omega, by omega, Or.inr (by omega)⟩,
      lg_mod1 (by omega)⟩

theorem key4b {n : ℕ} (h : Excl n) : ∃ m, GMove n m ∧ LG m := by
  rcases h with rfl | rfl | ⟨p, hp, hp6, rfl⟩
  · exact ⟨2, ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl rfl⟩, lg_two⟩
  · exact ⟨8, ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl rfl⟩, lg_eight⟩
  · have hp2 := hp.two_le
    exact ⟨p, ⟨p, dvd_mul_left p 2, hp.one_lt, by omega, hp.pos, Or.inl (by ring)⟩,
      (lg_mod5 hp6).2 hp⟩

theorem key2b {n : ℕ} (hn : n % 6 = 2) (h2 : n ≠ 2) (h8 : n ≠ 8) : ∃ m, GMove n m ∧ LG m := by
  by_cases hx : Excl (n - 4)
  · rcases hx with h | h | ⟨p, hp, hp6, h⟩
    · omega
    · have : n = 20 := by omega
      subst this
      exact ⟨18, ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl rfl⟩, lg_eighteen⟩
    · have hn' : n = 2 * (p + 2) := by omega
      subst hn'
      exact ⟨p + 2, ⟨p + 2, dvd_mul_left _ 2, by omega, by omega, by omega, Or.inl (by ring)⟩,
        lg_mod1 (by omega)⟩
  · exact ⟨n - 4, ⟨2, by omega, by norm_num, by omega, by omega, Or.inr (by omega)⟩,
      (lg_mod4 (by omega)).2 hx⟩

theorem key0b {n : ℕ} (hn : n % 6 = 0) (h0 : 0 < n) (h18 : n ≠ 18) :
    ∃ m, GMove n m ∧ LG m := by
  by_cases hx : Excl (n - 2)
  · rcases hx with h | h | ⟨p, hp, hp6, h⟩
    · have : n = 6 := by omega
      subst this
      exact ⟨2, ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr rfl⟩, lg_two⟩
    · omega
    · by_cases hy : Excl (n - 8)
      · rcases hy with h' | h' | ⟨q, hq, hq6, h'⟩
        · have : n = 12 := by omega
          subst this
          exact ⟨8, ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl rfl⟩, lg_eight⟩
        · have : n = 24 := by omega
          subst this
          exact ⟨18, ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl rfl⟩,
            lg_eighteen⟩
        · omega
      · exact ⟨n - 8, ⟨4, by omega, by norm_num, by omega, by omega, Or.inr (by omega)⟩,
          (lg_mod4 (by omega)).2 hy⟩
  · exact ⟨n - 2, ⟨2, by omega, by norm_num, by omega, by omega, Or.inl (by omega)⟩,
      (lg_mod4 (by omega)).2 hx⟩

/-- If `d ≡ 1 (mod 6)`, `d > 1` and `d * g ≡ 3 (mod 6)`, the move `d * g ↦ d * g - 2d`
lands on a number `≡ 1 (mod 6)`. -/
theorem move_sub_two {d g : ℕ} (hd : d % 6 = 1) (hd1 : 1 < d) (hn : (d * g) % 6 = 3) :
    ∃ m, GMove (d * g) m ∧ LG m := by
  have hg : g % 6 = 3 := by
    rcases res3 hn with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have h3 : 3 * d ≤ d * g := by nlinarith [show 3 ≤ g by omega]
  exact ⟨d * g - 2 * d, ⟨d, dvd_mul_right d g, hd1, by omega, by omega, Or.inr (by omega)⟩,
    lg_mod1 (by omega)⟩

theorem exists_prime_ne_three {n : ℕ} (hn0 : n ≠ 0) (hpow : ∀ a, n ≠ 3 ^ a) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p ≠ 3 := by
  by_contra hcon
  push Not at hcon
  exact hpow _ (Nat.eq_prime_pow_of_unique_prime_dvd hn0 (fun {q} hq hqn => hcon q hq hqn))

theorem prime_mod6_of_odd {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hodd : p % 2 = 1) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h3 : ¬ 3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h).symm
  omega

theorem key3b {n : ℕ} (hn : n % 6 = 3) (h3 : n ≠ 3) (hp : ¬ Pow3L n) :
    ∃ m, GMove n m ∧ LG m := by
  by_cases hpow : ∃ a, n = 3 ^ a
  · obtain ⟨a, rfl⟩ := hpow
    have ha0 : a ≠ 0 := by rintro rfl; norm_num at hn
    have ha1 : a ≠ 1 := by rintro rfl; norm_num at h3
    rcases Nat.even_or_odd a with hev | hodd
    · have ha2 : a = 2 := by
        by_contra h2
        apply hp
        refine ⟨a, ?_, hev, rfl⟩
        obtain ⟨u, hu⟩ := hev
        omega
      subst ha2
      exact ⟨3, ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩,
        lg_three⟩
    · obtain ⟨u, hu⟩ := hodd
      rcases (by omega : u = 1 ∨ 2 ≤ u) with rfl | hu2
      · subst hu
        exact ⟨18, ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩,
          lg_eighteen⟩
      · subst hu
        refine ⟨3 ^ (2 * u), ⟨3 ^ (2 * u), pow_dvd_pow 3 (by omega), ?_, ?_, by positivity,
          Or.inr ?_⟩, ?_⟩
        · exact Nat.one_lt_pow (by omega) (by norm_num)
        · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
        · rw [pow_succ]; ring
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨2 * u, by omega, ⟨u, by ring⟩, rfl⟩))))))
  · push Not at hpow
    obtain ⟨p, hpp, ⟨e, rfl⟩, hp3⟩ := exists_prime_ne_three (by omega) hpow
    have hpodd : p % 2 = 1 := by
      rcases res3 hn with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rcases prime_mod6_of_odd hpp hp3 hpodd with hp1 | hp5
    · exact move_sub_two hp1 hpp.one_lt hn
    · have he3 : e % 6 = 3 := by
        rcases res3 hn with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> omega
      have hp2 := hpp.two_le
      by_cases hepow : ∃ a, e = 3 ^ a
      · obtain ⟨a, rfl⟩ := hepow
        have ha0 : a ≠ 0 := by rintro rfl; norm_num at he3
        rcases (by omega : a = 1 ∨ 2 ≤ a) with rfl | ha2
        · -- n = 3p, move to p
          exact ⟨p, ⟨p, dvd_mul_right p _, hpp.one_lt, by omega, hpp.pos, Or.inr (by ring)⟩,
            (lg_mod5 hp5).2 hpp⟩
        · -- n = 3^a p with a ≥ 2, move to n - p
          have h9 : 9 ≤ (3 : ℕ) ^ a := by
            calc 9 = 3 ^ 2 := by norm_num
              _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha2
          have h9p : 9 * p ≤ p * 3 ^ a := by nlinarith
          obtain ⟨t, ht⟩ : ∃ t, (3 : ℕ) ^ a = 2 * t + 1 := ⟨(3 ^ a - 1) / 2, by omega⟩
          have hmt : p * 3 ^ a - p = 2 * (p * t) := by
            have : p * 3 ^ a = 2 * (p * t) + p := by rw [ht]; ring
            omega
          refine ⟨p * 3 ^ a - p, ⟨p, dvd_mul_right p _, hpp.one_lt, by omega, by omega,
            Or.inl (by omega)⟩, (lg_mod4 (by omega)).2 ?_⟩
          rintro (h | h | ⟨q, hq, -, h⟩)
          · omega
          · omega
          · have hq' : q = p * t := by omega
            rw [hq'] at hq
            exact Nat.not_prime_mul (by omega) (by omega) hq
      · push Not at hepow
        obtain ⟨q, hqp, ⟨f, rfl⟩, hq3⟩ := exists_prime_ne_three (by omega) hepow
        have hqodd : q % 2 = 1 := by
          rcases res3 he3 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        rcases prime_mod6_of_odd hqp hq3 hqodd with hq1 | hq5
        · have hre : p * (q * f) = q * (p * f) := by ring
          rw [hre] at hn ⊢
          exact move_sub_two hq1 hqp.one_lt hn
        · have hre : p * (q * f) = (p * q) * f := by ring
          rw [hre] at hn ⊢
          have hpq : (p * q) % 6 = 1 := by rw [Nat.mul_mod, hp5, hq5]
          have hpq1 : 1 < p * q := by nlinarith [hqp.two_le]
          exact move_sub_two hpq hpq1 hn

/-! ### The classification -/

theorem key (n : ℕ) (hn : 0 < n) : LG n ↔ ∀ m, GMove n m → ¬ LG m := by
  have hcases : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
    omega
  constructor
  · intro hL
    rcases hcases with h | h | h | h | h | h
    · have := (lg_mod0 h).1 hL
      subst this
      exact key_eighteen
    · exact key1 h
    · rcases (lg_mod2 h).1 hL with rfl | rfl
      · exact key_two
      · exact key_eight
    · rcases (lg_mod3 h).1 hL with rfl | h'
      · exact key_three
      · exact key_pow3 h'
    · exact key4a h ((lg_mod4 h).1 hL)
    · exact key_prime ((lg_mod5 h).1 hL)
  · intro hall
    by_contra hL
    have hex : ∃ m, GMove n m ∧ LG m := by
      rcases hcases with h | h | h | h | h | h
      · exact key0b h hn (fun h18 => hL ((lg_mod0 h).2 h18))
      · exact absurd (lg_mod1 h) hL
      · exact key2b h (fun h2 => hL ((lg_mod2 h).2 (Or.inl h2)))
          (fun h8 => hL ((lg_mod2 h).2 (Or.inr h8)))
      · exact key3b h (fun h3 => hL ((lg_mod3 h).2 (Or.inl h3)))
          (fun hp => hL ((lg_mod3 h).2 (Or.inr hp)))
      · exact key4b (by_contra fun hx => hL ((lg_mod4 h).2 hx))
      · exact key5b h (fun hp => hL ((lg_mod5 h).2 hp))
    obtain ⟨m, hm, hl⟩ := hex
    exact hall m hm hl

/-- **Classification of game G** (note 23, lines 5–9): for `n ≥ 1`, `n` is a losing
position if and only if `n` lies in the set `LG`. -/
theorem classification (n : ℕ) (hn : 0 < n) : GLose n ↔ LG n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [GLose, lose_iff, key n hn]
    constructor
    · intro h m hm hl
      obtain ⟨d, -, hd1, hdn, hm0, hmd⟩ := id hm
      have hlt : m < n := by omega
      exact h m hlt hm ((ih m hlt hm0).2 hl)
    · intro h m hlt hm hl
      obtain ⟨d, -, hd1, hdn, hm0, hmd⟩ := id hm
      exact h m hm ((ih m hlt hm0).1 hl)

end GameG

#print axioms GameG.classification
