import OMAStatements.S_mo_481674
import Mathlib.Tactic

/-!
Let Pₙ(z) be the generating series of row n and Eₙ(z) = (1+z)Pₙ(z).
The row differences are precisely the coefficients of
(1-z)Pₙ₊₁(z) = Eₙ'(z). Composing with the solution B of
(1-B)B' = 1+B therefore turns each row transition into differentiation.
The constant term of Eₙ(B) gives the desired factorial coefficient.
-/

namespace NetworkRows

open OMA.S_mo_481674 PowerSeries

private abbrev PS := PowerSeries ℚ

private noncomputable def row (n : ℕ) : PS := PowerSeries.mk fun k => (R n k : ℚ)
private noncomputable def E (n : ℕ) : PS := (1 + X) * row n

private theorem coeff_E_succ (n k : ℕ) :
    coeff (k+1) (E n) = (R n (k+1) : ℚ) + R n k := by
  simp [E, add_mul, row, coeff_succ_X_mul]

private theorem row_step (n : ℕ) :
    (1-X) * row (n+1) = derivative ℚ (E n) := by
  ext k
  rw [coeff_derivative, coeff_E_succ]
  cases k with
  | zero =>
    simp [sub_mul, row, R]
    ring
  | succ k =>
    simp only [sub_mul, one_mul, map_sub, coeff_succ_X_mul, row, coeff_mk]
    rw [R]
    push_cast
    ring

private theorem initial : (1-X) * E 0 = 1+X := by
  have h : (1-X) * row 0 = 1 := by
    ext k
    cases k <;> simp [sub_mul, row, R, coeff_succ_X_mul]
  calc
    (1-X) * E 0 = (1+X)*((1-X)*row 0) := by unfold E; ring
    _ = _ := by rw [h, mul_one]

private theorem transition (n : ℕ) :
    (1-X) * E (n+1) = (1+X) * derivative ℚ (E n) := by
  rw [← row_step, E]
  ring

private theorem constant_subst (f B : PS) (hB : B.constantCoeff = 0) :
    PowerSeries.constantCoeff (f.subst B) = f.constantCoeff := by
  have hs : HasSubst B := HasSubst.of_constantCoeff_zero hB
  have hz := constantCoeff_subst_eq_zero (a := B) hB (f - C f.constantCoeff)
    (by simp)
  change constantCoeff ((f - C f.constantCoeff).subst B) = 0 at hz
  have hC : (C f.constantCoeff).subst B = (C f.constantCoeff : PS) := subst_C _
  rw [subst_sub hs, hC, map_sub, constantCoeff_C] at hz
  exact sub_eq_zero.mp hz

private theorem row_derivatives (B : PS) (hB : B.constantCoeff = 0)
    (ode : derivative ℚ B * (1-B) = 1+B) (n : ℕ) :
    (E n).subst B = (derivative ℚ)^[n+1] B := by
  have hs : HasSubst B := HasSubst.of_constantCoeff_zero hB
  have hone : (1 : PS).subst B = 1 := by rw [← coe_substAlgHom hs, map_one]
  have hnz : (1-B) ≠ 0 := by
    intro h
    have hh := congrArg PowerSeries.constantCoeff h
    simp [hB] at hh
  induction n with
  | zero =>
    change (E 0).subst B = derivative ℚ B
    apply mul_left_cancel₀ hnz
    have h := congrArg (fun f : PS => f.subst B) initial
    have h' : (1-B) * (E 0).subst B = 1+B := by
      simpa [subst_mul hs, subst_sub hs, subst_add hs, hone, subst_X hs] using h
    rw [h', mul_comm (1-B), ode]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, derivative_subst hs]
    apply mul_left_cancel₀ hnz
    have h := congrArg (fun f : PS => f.subst B) (transition n)
    have h' : (1-B) * (E (n+1)).subst B = (1+B) * (derivative ℚ (E n)).subst B := by
      simpa [subst_mul hs, subst_sub hs, subst_add hs, hone, subst_X hs] using h
    rw [h', ← ode]
    ring

theorem result : type_of% @OMA.S_mo_481674.main := by
  intro B hB ode n
  have h := congrArg PowerSeries.constantCoeff (row_derivatives B hB ode n)
  rw [constant_subst _ _ hB, constantCoeff_iterate_derivative] at h
  have hc : PowerSeries.constantCoeff (E n) = (R n 0 : ℚ) := by
    rw [E, map_mul, map_add, map_one, constantCoeff_X, add_zero, one_mul,
      ← coeff_zero_eq_constantCoeff_apply]
    exact coeff_mk 0 _
  rwa [hc] at h

end NetworkRows

theorem OMA.solution : type_of% @OMA.S_mo_481674.main := NetworkRows.result
