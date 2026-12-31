module

public import KPZ.Proofs.Sec05.Grid.Cyclic

/-!
# Mesh size and close-pair estimate

The first estimate in Lemma 5.9 follows from the mesh energy
bound and the finite set of cyclic offsets.
-/

open MeasureTheory
open scoped ENNReal BigOperators

namespace KPZ

public theorem grid_mesh_size {L t : ℝ} (ht : 0 < t) (htL : t ≤ L) :
    ∃ N : ℕ, 0 < N ∧ t / 2 ≤ L / N ∧ L / N ≤ t := by
  let N := ⌈L / t⌉₊
  have ha : 1 ≤ L / t := (le_div_iff₀ ht).mpr (by simpa only [one_mul] using htL)
  have hlo : L / t ≤ (N : ℝ) := Nat.le_ceil _
  have hhi : (N : ℝ) < L / t + 1 := Nat.ceil_lt_add_one (zero_le_one.trans ha)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le (ha.trans hlo)
  refine ⟨N, Nat.cast_pos.mp hp, (le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
  · have hh : (N : ℝ) ≤ 2 * (L / t) := by linarith
    calc
      t / 2 * (N : ℝ) ≤ t / 2 * (2 * (L / t)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = L := by field_simp
  · have hh := (div_le_iff₀ ht).mp hlo
    rwa [mul_comm] at hh

/-- Uniform close-pair bound, the first inequality of Lemma 5.9. -/
public theorem grid_close_pairs (η : Mollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ A D : Measure Plane, IsFiniteMeasure A → IsFiniteMeasure D →
      (A.prod D) {p | torusNorm l (p.1 - p.2) ≤ h} ≤
        ENNReal.ofReal (C * h ^ 2 *
          Real.sqrt (pairDensity η l h A * pairDensity η l h D)) := by
  obtain ⟨r₀, hr₀, c, hc, hρ⟩ := grid_periodized_density_lower η
  let r := min r₀ 1
  have hr : 0 < r := lt_min hr₀ zero_lt_one
  have hr₁ : r ≤ 1 := min_le_right _ _
  let K : ℤ := ⌈8 / r + 1⌉
  let E := Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-K) K
  have hK₀ : 0 ≤ K := by
    have hh := Int.le_ceil (8 / r + 1)
    exact_mod_cast (show (0 : ℝ) ≤ (K : ℝ) from (by positivity : 0 ≤ 8 / r + 1).trans hh)
  have hE : 0 < E.card := Finset.card_pos.mpr
    ⟨0, Fintype.mem_piFinset.mpr fun _ => Finset.mem_Icc.mpr ⟨neg_nonpos.mpr hK₀, hK₀⟩⟩
  refine ⟨(E.card : ℝ) / c, div_pos (Nat.cast_pos.mpr hE) hc, ?_⟩
  intro l hl hlt h hh hh₁ A D hA hD
  have hL : 1 ≤ l.toReal := by exact_mod_cast ENNReal.toReal_mono hlt.ne hl
  have hL₀ : 0 < l.toReal := zero_lt_one.trans_le hL
  let t := r * h / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htL : t ≤ l.toReal := by
    have h := mul_le_mul hr₁ hh₁ hh.le zero_le_one
    dsimp [t]
    linarith
  obtain ⟨N, hN, hs₀, hs₁⟩ := grid_mesh_size ht htL
  let : NeZero N := ⟨hN.ne'⟩
  have hs : 0 < l.toReal / N := div_pos hL₀ (Nat.cast_pos.mpr hN)
  have hKR : (2 * h) / (l.toReal / N) + 1 ≤ (K : ℝ) := by
    apply le_trans _ (Int.le_ceil _)
    apply add_le_add_left
    calc
      (2 * h) / (l.toReal / N) ≤ (2 * h) / (t / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hs₀
      _ = 8 / r := by dsimp [t]; field_simp; norm_num
  have henergy (M : Measure Plane) [IsFiniteMeasure M] :
      (∑ i : Fin 2 → ZMod N, (M.real (gridCell l N i)) ^ 2) ≤
        (h ^ 2 / c) * pairDensity η l h M := by
    have hh' : 0 < c / h ^ 2 := by positivity
    have hdiag := grid_cyclic_energy hl hlt hh hh₁ η M (N := N) (r := r)
      (k := c / h ^ 2) (by dsimp [t] at hs₁; linarith)
      (fun x hx => hρ l h hh x (hx.trans_le
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)))
    have hhdiag : (∑ i : Fin 2 → ZMod N, (M.real (gridCell l N i)) ^ 2) ≤
        pairDensity η l h M / (c / h ^ 2) :=
      (le_div_iff₀ hh').2 (by simpa only [mul_comm] using hdiag)
    simpa only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc, mul_comm, mul_left_comm]
      using hhdiag
  have hmul := mul_le_mul (henergy A) (henergy D)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (henergy A))
  have hsqrt := Real.sqrt_le_sqrt hmul
  have hrewrite :
      (h ^ 2 / c * pairDensity η l h A) * (h ^ 2 / c * pairDensity η l h D) =
        (h ^ 2 / c) ^ 2 * (pairDensity η l h A * pairDensity η l h D) := by ring
  rw [hrewrite, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
  have hbound := (grid_close_real_le hL₀ A D K hKR).trans
    (mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg E.card))
  have hsub : {p : Plane × Plane | torusNorm l (p.1 - p.2) ≤ h} ⊆
      {p | torusNorm l (p.1 - p.2) < 2 * h} := fun p hp =>
    lt_of_le_of_lt (show torusNorm l (p.1 - p.2) ≤ h from hp) (by linarith)
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal (measure_ne_top (A.prod D) _)]
  apply ENNReal.ofReal_le_ofReal
  convert hbound using 1
  ring

end KPZ
