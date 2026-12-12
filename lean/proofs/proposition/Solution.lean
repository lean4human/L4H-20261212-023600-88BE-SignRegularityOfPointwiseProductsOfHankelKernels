import Target

private def XSet : Set ℝ := {0, 1, 2}
private def YSet : Set ℝ := {0, 1}

private noncomputable def F (t : ℝ) : ℝ :=
  if t = 0 then 1 else if t = 1 then 1 else if t = 2 then 2 else
    if t = 3 then 6 else 0

private noncomputable def G (t : ℝ) : ℝ :=
  if t = 0 then 1 else if t = 1 then 3 else if t = 2 then 6 else
    if t = 3 then 6 else 0

private def regular (X Y : Set ℝ) (H : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
      ∀ (x y : Fin n → ℝ), StrictMono x → StrictMono y →
        (∀ i, x i ∈ X) → (∀ j, y j ∈ Y) →
          0 ≤ sign * Matrix.det (fun (i j : Fin n) => H (x i + y j))

private theorem F_nonneg (t : ℝ) : 0 ≤ F t := by
  unfold F
  split_ifs <;> norm_num

private theorem G_nonneg (t : ℝ) : 0 ≤ G t := by
  unfold G
  split_ifs <;> norm_num

private theorem no_three_rows {n : ℕ} (hn : 3 ≤ n) (y : Fin n → ℝ)
    (hy : StrictMono y) (hmem : ∀ j, y j ∈ YSet) : False := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : y i0 < y i1 := hy (by simp [i0, i1])
  have h12 : y i1 < y i2 := hy (by simp [i1, i2])
  have h0 : y i0 = 0 ∨ y i0 = 1 := by simpa [YSet] using hmem i0
  have h1 : y i1 = 0 ∨ y i1 = 1 := by simpa [YSet] using hmem i1
  have h2 : y i2 = 0 ∨ y i2 = 1 := by simpa [YSet] using hmem i2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> linarith

private theorem F_two (x y : Fin 2 → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxmem : ∀ i, x i ∈ XSet) (hymem : ∀ j, y j ∈ YSet) :
    0 ≤ Matrix.det (fun (i j : Fin 2) => F (x i + y j)) := by
  rw [Matrix.det_fin_two (fun (i j : Fin 2) => F (x i + y j))]
  have hx0 : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 := by simpa [XSet] using hxmem 0
  have hx1 : x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2 := by simpa [XSet] using hxmem 1
  have hy0 : y 0 = 0 ∨ y 0 = 1 := by simpa [YSet] using hymem 0
  have hy1 : y 1 = 0 ∨ y 1 = 1 := by simpa [YSet] using hymem 1
  have hxx : x 0 < x 1 := hx (by decide)
  have hyy : y 0 < y 1 := hy (by decide)
  rcases hx0 with hx0 | hx0 | hx0 <;>
    rcases hx1 with hx1 | hx1 | hx1 <;>
    rcases hy0 with hy0 | hy0 <;>
    rcases hy1 with hy1 | hy1 <;>
    simp_all [F] <;> norm_num at *

private theorem G_two (x y : Fin 2 → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxmem : ∀ i, x i ∈ XSet) (hymem : ∀ j, y j ∈ YSet) :
    Matrix.det (fun (i j : Fin 2) => G (x i + y j)) ≤ 0 := by
  rw [Matrix.det_fin_two (fun (i j : Fin 2) => G (x i + y j))]
  have hx0 : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 := by simpa [XSet] using hxmem 0
  have hx1 : x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2 := by simpa [XSet] using hxmem 1
  have hy0 : y 0 = 0 ∨ y 0 = 1 := by simpa [YSet] using hymem 0
  have hy1 : y 1 = 0 ∨ y 1 = 1 := by simpa [YSet] using hymem 1
  have hxx : x 0 < x 1 := hx (by decide)
  have hyy : y 0 < y 1 := hy (by decide)
  rcases hx0 with hx0 | hx0 | hx0 <;>
    rcases hx1 with hx1 | hx1 | hx1 <;>
    rcases hy0 with hy0 | hy0 <;>
    rcases hy1 with hy1 | hy1 <;>
    simp_all [G] <;> norm_num at *

private theorem F_regular : regular XSet YSet F := by
  intro n hn
  by_cases h1 : n = 1
  · subst n
    refine ⟨1, Or.inl rfl, ?_⟩
    intro x y _ _ _ _
    rw [Matrix.det_fin_one (fun (i j : Fin 1) => F (x i + y j))]
    simpa using F_nonneg (x 0 + y 0)
  by_cases h2 : n = 2
  · subst n
    refine ⟨1, Or.inl rfl, ?_⟩
    intro x y hx hy hxmem hymem
    simpa using F_two x y hx hy hxmem hymem
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro x y _ hy _ hymem
    exact (no_three_rows (by omega) y hy hymem).elim

private theorem G_regular : regular XSet YSet G := by
  intro n hn
  by_cases h1 : n = 1
  · subst n
    refine ⟨1, Or.inl rfl, ?_⟩
    intro x y _ _ _ _
    rw [Matrix.det_fin_one (fun (i j : Fin 1) => G (x i + y j))]
    simpa using G_nonneg (x 0 + y 0)
  by_cases h2 : n = 2
  · subst n
    refine ⟨-1, Or.inr rfl, ?_⟩
    intro x y hx hy hxmem hymem
    have hdet := G_two x y hx hy hxmem hymem
    nlinarith
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro x y _ hy _ hymem
    exact (no_three_rows (by omega) y hy hymem).elim

private def row0 : Fin 2 → ℝ := fun i => i.val
private def row1 : Fin 2 → ℝ := fun i => i.val + 1

private theorem row0_mono : StrictMono row0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [row0] at *

private theorem row1_mono : StrictMono row1 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [row1] at *

private theorem row0_X : ∀ i, row0 i ∈ XSet := by
  intro i
  fin_cases i <;> norm_num [row0, XSet]

private theorem row1_X : ∀ i, row1 i ∈ XSet := by
  intro i
  fin_cases i <;> norm_num [row1, XSet]

private theorem row0_Y : ∀ i, row0 i ∈ YSet := by
  intro i
  fin_cases i <;> norm_num [row0, YSet]

private theorem det_positive :
    Matrix.det (fun (i j : Fin 2) => F (row0 i + row0 j) * G (row0 i + row0 j)) =
      3 := by
  rw [Matrix.det_fin_two (fun (i j : Fin 2) =>
    F (row0 i + row0 j) * G (row0 i + row0 j))]
  norm_num [F, G, row0]

private theorem det_negative :
    Matrix.det (fun (i j : Fin 2) => F (row1 i + row0 j) * G (row1 i + row0 j)) =
      -36 := by
  rw [Matrix.det_fin_two (fun (i j : Fin 2) =>
    F (row1 i + row0 j) * G (row1 i + row0 j))]
  norm_num [F, G, row0, row1]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hprod : regular XSet YSet (fun t => F t * G t) :=
    h XSet YSet F G F_regular G_regular
  obtain ⟨sign, hsign, hbound⟩ := hprod 2 (by omega)
  have hpos := hbound row0 row0 row0_mono row0_mono row0_X row0_Y
  have hneg := hbound row1 row0 row1_mono row0_mono row1_X row0_Y
  rw [det_positive] at hpos
  rw [det_negative] at hneg
  rcases hsign with rfl | rfl
  · norm_num at hneg
  · norm_num at hpos
