import Target

open Polynomial

theorem GyB.ev (m d : ℕ) (g : Fin m → ℝ[X]) :
    MvPolynomial.eval g (MvPolynomial.esymm (Fin m) ℝ[X] d) =
      ∑ t ∈ Finset.powersetCard d Finset.univ, ∏ i ∈ t, g i := by
  simp [MvPolynomial.esymm, map_sum, map_prod]

theorem GyB.s31 (g : Fin 3 → ℝ[X]) :
    ∑ t ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 3)), ∏ i ∈ t, g i = g 0 + g 1 + g 2 := by
  rw [show Finset.powersetCard 1 (Finset.univ : Finset (Fin 3)) = {{0}, {1}, {2}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [add_assoc]

theorem GyB.s32 (g : Fin 3 → ℝ[X]) :
    ∑ t ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)), ∏ i ∈ t, g i =
      g 0 * g 1 + g 0 * g 2 + g 1 * g 2 := by
  rw [show Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) = {{0, 1}, {0, 2}, {1, 2}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  ring

theorem GyB.s21 (g : Fin 2 → ℝ[X]) :
    ∑ t ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)), ∏ i ∈ t, g i = g 0 + g 1 := by
  rw [show Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)) = {{0}, {1}} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp

theorem GyB.s22 (g : Fin 2 → ℝ[X]) :
    ∑ t ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)), ∏ i ∈ t, g i = g 0 * g 1 := by
  rw [show Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {{0, 1}} by decide,
    Finset.sum_singleton, Finset.prod_pair (by decide)]

theorem GyB.s11 (g : Fin 1 → ℝ[X]) :
    ∑ t ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 1)), ∏ i ∈ t, g i = g 0 := by
  rw [show Finset.powersetCard 1 (Finset.univ : Finset (Fin 1)) = {{0}} by decide,
    Finset.sum_singleton, Finset.prod_singleton]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro H
  have h := H 3 2 1 (by norm_num) (by norm_num) (by norm_num)
  dsimp only [Nat.reduceSub, Nat.reduceAdd] at h
  simp only [GyB.ev, GyB.s31, GyB.s32, GyB.s21, GyB.s22, GyB.s11] at h
  have key : ∃ F : ℝ[X], F = 2 * X ^ 4 + 4 * X ^ 6 + 3 * X ^ 8 + X ^ 10 ∧
      ∀ k : ℕ, 1 ≤ k → k < F.natDegree → F.coeff (k - 1) * F.coeff (k + 1) ≤ F.coeff k ^ 2 := by
    refine ⟨_, ?_, h⟩
    simp [Finset.sum_range_succ]
    ring
  obtain ⟨F, rfl, hF⟩ := key
  have c4 : (2 * X ^ 4 + 4 * X ^ 6 + 3 * X ^ 8 + X ^ 10 : ℝ[X]).coeff 4 = 2 := by
    simp [coeff_X_pow, coeff_ofNat_mul]
  have c5 : (2 * X ^ 4 + 4 * X ^ 6 + 3 * X ^ 8 + X ^ 10 : ℝ[X]).coeff 5 = 0 := by
    simp [coeff_X_pow, coeff_ofNat_mul]
  have c6 : (2 * X ^ 4 + 4 * X ^ 6 + 3 * X ^ 8 + X ^ 10 : ℝ[X]).coeff 6 = 4 := by
    simp [coeff_X_pow, coeff_ofNat_mul]
  have c10 : (2 * X ^ 4 + 4 * X ^ 6 + 3 * X ^ 8 + X ^ 10 : ℝ[X]).coeff 10 = 1 := by
    simp [coeff_X_pow, coeff_ofNat_mul]
  have hdeg : 10 ≤ (2 * X ^ 4 + 4 * X ^ 6 + 3 * X ^ 8 + X ^ 10 : ℝ[X]).natDegree :=
    le_natDegree_of_ne_zero (by rw [c10]; norm_num)
  have := hF 5 (by norm_num) (by omega)
  rw [show 5 - 1 = 4 from rfl, show 5 + 1 = 6 from rfl, c4, c5, c6] at this
  norm_num at this
