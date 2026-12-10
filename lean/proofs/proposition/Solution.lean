-- trureturing-ref: 535a61d9363636db5c5fc9d172ae6101e76f057a
import Target
import D5.S3.Quantum.Matrix.EmbeddablePickRefutation

open Matrix MeasureTheory
open scoped BigOperators
open D5.S3.Quantum.Matrix.InfinitelyDivisiblePickRefutation

private noncomputable def embeddablePickAtomicMeasure {k : ℕ} (t w : Fin k → ℝ) :
    Measure ℝ :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac (t i)

private theorem embeddablePickIntegralAtomic {k : ℕ} {t w : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) (g : ℝ → ℝ) :
    (∫ x, g x ∂embeddablePickAtomicMeasure t w) = ∑ i, w i * g (t i) := by
  have hi (i : Fin k) :
      Integrable g (ENNReal.ofReal (w i) • Measure.dirac (t i)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [embeddablePickAtomicMeasure, integral_finsetSum_measure (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Quantum.Matrix.EmbeddablePickRefutation.result
  intro k a b t w hb ht hw hpos n A hA htri hdiag
  let μ := embeddablePickAtomicMeasure t w
  have hfinite : μ Set.univ ≠ ⊤ := by
    change (embeddablePickAtomicMeasure t w) Set.univ ≠ ⊤
    rw [embeddablePickAtomicMeasure, Measure.finsetSum_apply]
    apply ENNReal.sum_ne_top.mpr
    intro i _
    simpa only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ (t i)),
      smul_eq_mul, mul_one] using
      (ENNReal.ofReal_ne_top : ENNReal.ofReal (w i) ≠ ⊤)
  have hsupport : ∀ᵐ s ∂μ, 0 < s := by
    change ∀ᵐ s ∂embeddablePickAtomicMeasure t w, 0 < s
    rw [embeddablePickAtomicMeasure, ae_finsetSum_measure_iff]
    intro i _
    apply Measure.ae_smul_measure _ (ENNReal.ofReal (w i))
    simpa [ae_dirac_eq] using ht i
  have hvalue (x : ℝ) (hx : 0 < x) : 0 < embeddablePickValue a b μ x := by
    change 0 < a + b * x + ∫ s, (s * x - 1) / (s + x) ∂embeddablePickAtomicMeasure t w
    rw [embeddablePickIntegralAtomic hw]
    exact hpos x hx
  have hshift (s : ℝ) (hs : 0 ≤ s) : IsUnit (A + s • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
    have hupper : (A + s • (1 : Matrix (Fin n) (Fin n) ℝ)).IsUpperTriangular := by
      intro i j hij
      change j < i at hij
      have hne : i ≠ j := ne_of_gt hij
      have hone : (1 : Matrix (Fin n) (Fin n) ℝ) i j = 0 := Matrix.one_apply_ne hne
      simp only [Matrix.add_apply, Matrix.smul_apply, htri i j hij, hone, smul_zero, add_zero]
    rw [Matrix.det_of_isUpperTriangular hupper]
    apply isUnit_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      ne_of_gt (add_pos_of_pos_of_nonneg (hdiag i) hs)
  have himage : embeddablePickImage a b μ A = pickCalc a b t w A := by
    ext i j
    simp only [embeddablePickImage, μ, Matrix.add_apply, Matrix.of_apply,
      embeddablePickIntegralAtomic hw, pickCalc, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, embeddablePickKernel]
  change EmbeddablePickMatrix (pickCalc a b t w A)
  rw [← himage]
  exact h a b μ hb hfinite hsupport hvalue n A hA hshift
