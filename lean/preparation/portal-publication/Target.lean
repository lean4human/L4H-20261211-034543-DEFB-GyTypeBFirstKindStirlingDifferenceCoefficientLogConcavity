import Mathlib

def wishpool_target_prop : Prop :=
  let x : ℕ → Polynomial ℝ := fun i =>
    Finset.sum (Finset.range (i + 1)) (fun d => (Polynomial.X : Polynomial ℝ) ^ (2 * d))
  let e : ℕ → ℕ → Polynomial ℝ := fun m d =>
    MvPolynomial.eval (fun i : Fin m => x (i.val + 1))
      (MvPolynomial.esymm (Fin m) (Polynomial ℝ) d)
  ∀ n p j : ℕ, 1 ≤ j → j ≤ p → p ≤ n →
    let difference :=
      e n (n - p) * e p (p - j) * e (n - 1) (n - j) -
        e (n - 1) (n - p) * e (p - 1) (p - j) * e n (n - j)
    ∀ k : ℕ, 1 ≤ k → k < difference.natDegree →
      difference.coeff (k - 1) * difference.coeff (k + 1) ≤ difference.coeff k ^ 2
