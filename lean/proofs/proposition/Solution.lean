import Target

open PowerSeries

/-- The polynomial operator in Bala's formula acts by differentiation after substitution. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro S hzero hD n
  have hS0 : constantCoeff S = 0 := by
    rwa [← coeff_zero_eq_constantCoeff]
  have hSub : HasSubst S := HasSubst.of_constantCoeff_zero' hS0
  let u : Polynomial ℚ := 1 + Polynomial.X ^ 2
  let L (g : Polynomial ℚ) := u * (u * g).derivative
  let H (g : Polynomial ℚ) := subst S (↑(u * g) : PowerSeries ℚ)
  let D : PowerSeries ℚ → PowerSeries ℚ := derivative
  have hU : subst S (u : PowerSeries ℚ) = 1 + S ^ 2 := by
    rw [subst_coe hSub]
    simp [u]
  have hIntertwine (g : Polynomial ℚ) : D (H g) = H (L g) := by
    change derivative (subst S (↑(u * g) : PowerSeries ℚ)) =
      subst S (↑(u * (u * (u * g).derivative)) : PowerSeries ℚ)
    rw [derivative_subst hSub, derivative_coe, hD]
    simp only [Polynomial.coe_mul, subst_mul hSub, hU]
    ring
  have hIter (j : ℕ) : D^[j] (1 + S ^ 2) = H (balaG j) := by
    induction j with
    | zero =>
      change 1 + S ^ 2 = subst S (↑(u * 1) : PowerSeries ℚ)
      rw [mul_one, hU]
    | succ j ih =>
      have hNext : balaG (j + 1) = L (balaG j) := by
        unfold balaG
        rw [Function.iterate_succ_apply']
      rw [Function.iterate_succ_apply', ih, hNext, hIntertwine]
  have hConstant (g : Polynomial ℚ) : coeff 0 (H g) = g.eval 0 := by
    rw [coeff_zero_eq_constantCoeff]
    change MvPowerSeries.constantCoeff (subst S (↑(u * g) : PowerSeries ℚ)) = _
    rw [constantCoeff_subst_of_constantCoeff_zero hS0]
    simp [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, u]
  have hCoeff := congrArg (coeff 0) (hIter (2 * n))
  change coeff 0 (derivative^[2 * n] (1 + S ^ 2)) =
    coeff 0 (H (balaG (2 * n))) at hCoeff
  simpa only [coeff_iterate_derivative, zero_add, Nat.one_ascFactorial, hConstant] using hCoeff.symm
