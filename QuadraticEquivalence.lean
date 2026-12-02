import Mathlib.Tactic

/-- Definition of F_{x,t}^{(k)}(n) = t²(kx - n)² - 2nxt -/
def F (k x t n : ℤ) : ℤ :=
  t ^ 2 * (k * x - n) ^ 2 - 2 * n * x * t

/-- Quadratic Equivalence Theorem (self-contained version incorporating the remark):
    For k ≥ 4, n ≥ 2, and x ≥ ⌊n/4⌋ + 1:
    1) ∃ y, z ∈ ℕ* such that k/n = 1/x + 1/y + 1/z and (y+z)/(2(kx-n)) = yz/(2nx) ∈ ℕ*
    ↔
    2) ∃ t ∈ ℕ*, ∃ m ∈ ℕ such that F_{x,t}^{(k)}(n) = m², and setting
       y = t(kx - n) + m, z = t(kx - n) - m, we have y, z ∈ ℕ*,
       k/n = 1/x + 1/y + 1/z, and t = (y+z)/(2(kx-n)) = yz/(2nx). -/
theorem quadratic_equivalence_self_contained
    (k n x : ℕ)
    (hk : 4 ≤ k) (hn : 2 ≤ n) (hx : n / 4 + 1 ≤ x) :
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧
      (k : ℚ) / n = 1 / x + 1 / y + 1 / z ∧
      ∃ t : ℕ, 0 < t ∧ (y : ℤ) + z = 2 * t * (k * x - n) ∧ (y : ℤ) * z = 2 * n * x * t) ↔
    (∃ t m : ℕ, 0 < t ∧ F k x t n = (m : ℤ) ^ 2 ∧
      let y : ℤ := (t : ℤ) * ((k : ℤ) * x - n) + m
      let z : ℤ := (t : ℤ) * ((k : ℤ) * x - n) - m
      0 < y ∧ 0 < z ∧
      (k : ℚ) / n = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) ∧
      (t : ℚ) = ((y : ℚ) + z) / (2 * ((k : ℚ) * x - n)) ∧
      (t : ℚ) = ((y : ℚ) * z) / (2 * n * x)) := by
  -- Proof that x ≥ ⌊n/4⌋ + 1 and k ≥ 4 ensure kx > n and x > 0
  have hkx_nat : n < k * x := by
    have hdiv4 : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
    have hmod4 : n % 4 < 4 := Nat.mod_lt n (by omega)
    have h4x : n < 4 * x := by nlinarith
    have h4k : 4 * x ≤ k * x := Nat.mul_le_mul_right x hk
    omega
  have hkx_pos : (0 : ℤ) < (k : ℤ) * x - n := by omega
  have hx_pos : 0 < x := by
    by_contra h; simp at h; subst h; omega
  constructor
  · -- Direction (1) ⇒ (2)
    rintro ⟨y, z, hy, hz, h1, t, ht_pos, hS, hP⟩
    let S : ℤ := (y : ℤ) + z
    let P : ℤ := (y : ℤ) * z
    have hS_def : S = 2 * (t : ℤ) * ((k : ℤ) * x - n) := hS
    have hP_def : P = 2 * (n : ℤ) * x * t := hP
    let Delta : ℤ := (2 * (t : ℤ) * ((k : ℤ) * x - n)) ^ 2 - 4 * (2 * n * x * t)
    have hDelta_eq : Delta = 4 * F k x t n := by
      dsimp [Delta, F]; ring
    have hDelta_sq : Delta = ((y : ℤ) - z) ^ 2 := by
      calc
        Delta = S ^ 2 - 4 * P := by dsimp [Delta]; rw [hS_def, hP_def]
        _ = ((y : ℤ) + z) ^ 2 - 4 * ((y : ℤ) * z) := by dsimp [S, P]
        _ = ((y : ℤ) - z) ^ 2 := by ring
    let d : ℤ := (t : ℤ) * ((k : ℤ) * x - n) - z
    have h_diff_even : (y : ℤ) - z = 2 * d := by
      dsimp [d]
      have : (y : ℤ) + z = 2 * (t : ℤ) * ((k : ℤ) * x - n) := hS_def
      linarith
    let m : ℕ := d.natAbs
    have hF_sq : F k x t n = (m : ℤ) ^ 2 := by
      have hm_sq : (m : ℤ) ^ 2 = d ^ 2 := Int.natAbs_sq d
      linarith [hDelta_eq, hDelta_sq, show ((y : ℤ) - z) ^ 2 = 4 * d ^ 2 by rw [h_diff_even]; ring]
    refine ⟨t, m, ht_pos, hF_sq, ?_⟩
    dsimp only
    have hn_q : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hx_q : (x : ℚ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
    have hkx_q : (k : ℚ) * x - n ≠ 0 := by
      have : (0 : ℚ) < (k : ℚ) * x - n := by exact_mod_cast hkx_pos
      exact ne_of_gt this
    rcases Int.natAbs_eq d with hm_pos_case | hm_neg_case
    · have hy_form : (t : ℤ) * ((k : ℤ) * x - n) + (m : ℤ) = y := by
        dsimp [m, d] at hm_pos_case; linarith
      have hz_form : (t : ℤ) * ((k : ℤ) * x - n) - (m : ℤ) = z := by
        dsimp [m, d] at hm_pos_case; linarith
      rw [hy_form, hz_form]
      push_cast
      refine ⟨by omega, by omega, h1, ?_, ?_⟩
      · have hS_q : (y : ℚ) + z = 2 * t * ((k : ℚ) * x - n) := by exact_mod_cast hS
        rw [hS_q]; field_simp
      · have hP_q : (y : ℚ) * z = 2 * n * x * t := by exact_mod_cast hP
        rw [hP_q]; field_simp
    · have hy_form : (t : ℤ) * ((k : ℤ) * x - n) + (m : ℤ) = z := by
        dsimp [m, d] at hm_neg_case; linarith
      have hz_form : (t : ℤ) * ((k : ℤ) * x - n) - (m : ℤ) = y := by
        dsimp [m, d] at hm_neg_case; linarith
      rw [hy_form, hz_form]
      push_cast
      refine ⟨by omega, by omega, by linarith, ?_, ?_⟩
      · have hS_q : (z : ℚ) + y = 2 * t * ((k : ℚ) * x - n) := by
          have : (z : ℤ) + y = 2 * (t : ℤ) * ((k : ℤ) * x - n) := by linarith
          exact_mod_cast this
        rw [hS_q]; field_simp
      · have hP_q : (z : ℚ) * y = 2 * n * x * t := by
          have : (z : ℤ) * y = 2 * (n : ℤ) * x * t := by linarith
          exact_mod_cast this
        rw [hP_q]; field_simp
  · -- Direction (2) ⇒ (1)
    rintro ⟨t, m, ht_pos, hF_sq, _⟩
    let y : ℤ := (t : ℤ) * ((k : ℤ) * x - n) + m
    let z : ℤ := (t : ℤ) * ((k : ℤ) * x - n) - m
    have hy_plus_z : y + z = 2 * (t : ℤ) * ((k : ℤ) * x - n) := by
      dsimp [y, z]; ring
    have hy_mul_z : y * z = 2 * (n : ℤ) * x * t := by
      have h_alg : y * z = (t : ℤ) ^ 2 * ((k : ℤ) * x - n) ^ 2 - (m : ℤ) ^ 2 := by
        dsimp [y, z]; ring
      unfold F at hF_sq
      linarith
    have hy_pos : 0 < y := by
      have : (0 : ℤ) < (t : ℤ) * ((k : ℤ) * x - n) := mul_pos (by omega) hkx_pos
      dsimp [y]; omega
    have hz_pos : 0 < z := by
      unfold F at hF_sq
      have h2nxt : (0 : ℤ) < 2 * (n : ℤ) * x * t := by positivity
      have hm_sq_lt : (m : ℤ) ^ 2 < ((t : ℤ) * ((k : ℤ) * x - n)) ^ 2 := by linarith
      have hm_lt : (m : ℤ) < (t : ℤ) * ((k : ℤ) * x - n) := by nlinarith
      dsimp [z]; omega
    have hn_q : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hx_q : (x : ℚ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
    have hy_q : (y : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hy_pos
    have hz_q : (z : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hz_pos
    have hkx_q : (k : ℚ) * x - n ≠ 0 := by
      have : (0 : ℚ) < (k : ℚ) * x - n := by exact_mod_cast hkx_pos
      exact ne_of_gt this
    have hy_plus_z_q : (y : ℚ) + z = 2 * t * ((k : ℚ) * x - n) := by exact_mod_cast hy_plus_z
    have hy_mul_z_q : (y : ℚ) * z = 2 * n * x * t := by exact_mod_cast hy_mul_z
    have ht_q : (t : ℚ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    have h_ratio : ((y : ℚ) + z) / ((y : ℚ) * z) = ((k : ℚ) * x - n) / (n * x) := by
      rw [hy_plus_z_q, hy_mul_z_q]
      field_simp
    have h_inv : (1 : ℚ) / (y : ℚ) + 1 / (z : ℚ) = (k : ℚ) / n - 1 / (x : ℚ) := by
      have h1 : (1 : ℚ) / (y : ℚ) + 1 / (z : ℚ) = ((y : ℚ) + z) / ((y : ℚ) * z) := by
        field_simp; ring
      rw [h1, h_ratio]
      field_simp
    -- Cast y, z > 0 cleanly to natural numbers y_nat, z_nat ∈ ℕ*
    have hy_toNat : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg (le_of_lt hy_pos)
    have hz_toNat : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg (le_of_lt hz_pos)
    have hy_toNat_q : ((y.toNat : ℕ) : ℚ) = (y : ℚ) := by exact_mod_cast hy_toNat
    have hz_toNat_q : ((z.toNat : ℕ) : ℚ) = (z : ℚ) := by exact_mod_cast hz_toNat
    refine ⟨y.toNat, z.toNat, by omega, by omega, ?_, t, ht_pos, ?_, ?_⟩
    · rw [hy_toNat_q, hz_toNat_q]; linarith
    · rw [hy_toNat, hz_toNat]; exact hy_plus_z
    · rw [hy_toNat, hz_toNat]; exact hy_mul_z
