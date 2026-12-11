import Mathlib

/-- Bala's 22 Dec 2025 formula (source §3): `g_0 = 1`, `g_{j+1} = u (u g_j)'`, `u = 1 + s^2`. -/
noncomputable def balaG (j : ℕ) : Polynomial ℚ :=
  (fun g : Polynomial ℚ =>
    (1 + Polynomial.X ^ 2) * Polynomial.derivative ((1 + Polynomial.X ^ 2) * g))^[j] 1

def wishpool_target_prop : Prop :=
  ∀ S : PowerSeries ℚ, PowerSeries.coeff 0 S = 0 →
    PowerSeries.derivative (R := ℚ) S = (1 + S ^ 2) ^ 2 →
    ∀ n : ℕ, (balaG (2 * n)).eval 0 =
      ((2 * n).factorial : ℚ) * PowerSeries.coeff (2 * n) (1 + S ^ 2)
