import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

abbrev Pt316 (d : ℕ) := Fin d → ℝ

noncomputable def dim316 {d : ℕ} (S : Finset (Pt316 d)) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (S : Set (Pt316 d)))

def supporting316 {d : ℕ} (S T : Finset (Pt316 d)) : Prop :=
  T.Nonempty ∧ ∃ L : Pt316 d →ₗ[ℝ] ℝ, ∃ a : ℝ,
    (∀ x ∈ S, L x ≤ a) ∧ ∀ x ∈ S, (x ∈ T ↔ L x = a)

noncomputable def faces316 {d : ℕ} (S : Finset (Pt316 d)) (k : ℕ) :
    Finset (Finset (Pt316 d)) := by
  classical
  exact S.powerset.filter fun T => supporting316 S T ∧ dim316 T = k

noncomputable def f316 {d : ℕ} (S : Finset (Pt316 d)) (k : ℕ) : ℕ :=
  (faces316 S k).card

def wishpool_target_prop : Prop :=
  ∀ v e f : ℕ,
    (∃ S : Finset (Pt316 3), dim316 S = 3 ∧ f316 S 0 = v ∧ f316 S 1 = e ∧
      f316 S 2 = f) ↔
    v + f = e + 2 ∧ f + 4 ≤ 2 * v ∧ v + 4 ≤ 2 * f