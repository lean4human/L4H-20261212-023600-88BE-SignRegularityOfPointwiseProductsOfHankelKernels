import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (X Y : Set ℝ),
    let signRegular : (ℝ → ℝ) → Prop := fun H =>
      ∀ n : ℕ, 0 < n →
        ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
          ∀ (x y : Fin n → ℝ), StrictMono x → StrictMono y →
            (∀ i, x i ∈ X) → (∀ j, y j ∈ Y) →
              0 ≤ sign * Matrix.det (fun (i j : Fin n) => H (x i + y j))
    ∀ (F G : ℝ → ℝ), signRegular F → signRegular G →
      signRegular (fun t => F t * G t)
