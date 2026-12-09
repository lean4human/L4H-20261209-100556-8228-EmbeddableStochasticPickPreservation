import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Matrix MeasureTheory
open scoped BigOperators

/-- Remark 3.28. A nonsingular row-stochastic matrix with a real Markov generator. -/
def EmbeddablePickMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ((∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 1) ∧ IsUnit A.det ∧
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, i ≠ j → 0 ≤ B i j) ∧
      (∀ i, ∑ j, B i j = 0) ∧ NormedSpace.exp B = A

/-- The scalar kernel in Lemma 2.8, evaluated on the positive real axis. -/
noncomputable def embeddablePickValue (a b : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ :=
  a + b * x + ∫ t, (t * x - 1) / (t + x) ∂μ

/-- The resolvent kernel in Remark 2.9. -/
noncomputable def embeddablePickKernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  t • 1 - (1 + t ^ 2) • (A + t • 1)⁻¹

/-- The matrix value in Remark 2.9, integrated entry by entry. -/
noncomputable def embeddablePickImage {n : ℕ} (a b : ℝ) (μ : Measure ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  a • 1 + b • A + Matrix.of (fun i j => ∫ t, embeddablePickKernel A t i j ∂μ)

/-- Johnson, Mondal and Tsatsomeros, arXiv:2609.06298v1, Table 2, row 13.
The shifted determinant condition says that the spectrum avoids the nonpositive real axis. -/
def wishpool_target_prop : Prop :=
  ∀ (a b : ℝ) (μ : Measure ℝ), 0 ≤ b → μ Set.univ ≠ ⊤ →
    (∀ᵐ t ∂μ, 0 < t) →
    (∀ x : ℝ, 0 < x → 0 < embeddablePickValue a b μ x) →
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), EmbeddablePickMatrix A →
      (∀ t : ℝ, 0 ≤ t → IsUnit (A + t • 1).det) →
      EmbeddablePickMatrix (embeddablePickImage a b μ A)
