module

public import YMFlow.M1.Proofs.Cubes.Count

/-!
# Cubes: the sums of the weights, the external links and the face links

* `Σ_e Σ_γ (1 + dep(e.1_γ))^{-2} ≤ 96 L⁴/R`;
* an external link has a coordinate of depth `0`, so there are at most `96 L⁴/R` of them;
* the face links of `Y₀` (internal links whose initial point has a coordinate `0` or `R - 1`) are at
  most `32 R³`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Cubes

open YMFlow

variable {L : ℕ+}

theorem prod_ite_dir (γ : Dir) (A B : ℝ) : ∏ δ : Dir, (if δ = γ then A else B) = A * B ^ 3 := by
  rw [Fin.prod_univ_four]
  fin_cases γ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, if_true,
    if_false, Fin.reduceEq] <;> ring

/-- The weight of a link. -/
def weight (R : ℕ) (e : Link (Torus L)) : ℝ :=
  ∑ γ, 1 / ((1 : ℝ) + dep1 (cubeCount (L : ℕ) R) R (e.1 γ).val) ^ 2

theorem weight_nonneg (R : ℕ) (e : Link (Torus L)) : 0 ≤ weight R e :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem sum_weight (R : ℕ) (hR : 2 ≤ R) (hRL : R ^ 2 ≤ (L : ℕ)) :
    ∑ e : Link (Torus L), weight R e ≤ 96 * ((L : ℕ) : ℝ) ^ 4 / R := by
  set S : ℝ := ∑ v ∈ Finset.range (L : ℕ), 1 / ((1 : ℝ) + dep1 (cubeCount (L : ℕ) R) R v) ^ 2 with hS
  have h2 : ∀ γ : Dir, ∑ x : Pt (Torus L), 1 / ((1 : ℝ) + dep1 (cubeCount (L : ℕ) R) R (x γ).val) ^ 2
      = ((L : ℕ) : ℝ) ^ 3 * S :=
    fun γ => sum_coord γ (fun v => 1 / ((1 : ℝ) + dep1 (cubeCount (L : ℕ) R) R v) ^ 2)
  have h1 : ∑ e : Link (Torus L), weight R e = 16 * ((L : ℕ) : ℝ) ^ 3 * S := by
    rw [Fintype.sum_prod_type]
    have : ∀ x : Pt (Torus L), ∑ α : Dir, weight R (x, α) =
        4 * ∑ γ, 1 / ((1 : ℝ) + dep1 (cubeCount (L : ℕ) R) R (x γ).val) ^ 2 := by
      intro x
      simp only [weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
    rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl fun γ _ => h2 γ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [h1]
  have h3 := sum_weight1 (L := L) R (by omega)
  have h4 := weight1_le (L := L) R hR hRL
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  rw [le_div_iff₀ hR0]
  have h5 : S * R ≤ 6 * (L : ℕ) := (mul_le_mul_of_nonneg_right h3 hR0.le).trans h4
  calc 16 * ((L : ℕ) : ℝ) ^ 3 * S * R = 16 * ((L : ℕ) : ℝ) ^ 3 * (S * R) := by ring
    _ ≤ 16 * ((L : ℕ) : ℝ) ^ 3 * (6 * (L : ℕ)) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 96 * ((L : ℕ) : ℝ) ^ 4 := by ring

/-- A link internal to no cube has a coordinate of depth `0` at its initial point. -/
theorem ext_dep {R : ℕ} (hR : 0 < R) (e : Link (Torus L))
    (h : ¬ ∃ k : CubeIdx (L : ℕ) R, InternalK R k e) :
    ∃ γ, dep1 (cubeCount (L : ℕ) R) R (e.1 γ).val = 0 := by
  by_contra h'
  push Not at h'
  have hx0 : ∀ γ, 0 < dep1 (cubeCount (L : ℕ) R) R (e.1 γ).val := fun γ => Nat.pos_of_ne_zero (h' γ)
  have hd : ∀ γ, pdist e.1 e.1 < dep1 (cubeCount (L : ℕ) R) R (e.1 γ).val := by
    intro γ
    have : pdist e.1 e.1 = 0 := by unfold pdist; simp [CoordAbs.cabs]
    rw [this]; exact hx0 γ
  obtain ⟨h1, h2⟩ := near_in_cube hR e.1 e.1 hx0 hd
  exact h ⟨_, h1, h2 e.2⟩

theorem one_le_weight {R : ℕ} (hR : 0 < R) (e : Link (Torus L))
    (h : ¬ ∃ k : CubeIdx (L : ℕ) R, InternalK R k e) : 1 ≤ weight R e := by
  obtain ⟨γ, hγ⟩ := ext_dep hR e h
  have : 1 / ((1 : ℝ) + dep1 (cubeCount (L : ℕ) R) R (e.1 γ).val) ^ 2 = 1 := by rw [hγ]; simp
  rw [← this]
  exact Finset.single_le_sum (f := fun γ => 1 / ((1 : ℝ) +
    dep1 (cubeCount (L : ℕ) R) R (e.1 γ).val) ^ 2) (fun _ _ => by positivity) (Finset.mem_univ γ)

open Classical in
/-- The number of external links is at most `96 L⁴/R`. -/
theorem card_ext_le (R : ℕ) (hR : 2 ≤ R) (hRL : R ^ 2 ≤ (L : ℕ)) :
    ((Finset.univ.filter fun e : Link (Torus L) => ¬ ∃ k : CubeIdx (L : ℕ) R, InternalK R k e).card : ℝ)
      ≤ 96 * ((L : ℕ) : ℝ) ^ 4 / R := by
  refine le_trans ?_ (sum_weight R hR hRL)
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine (Finset.sum_le_sum fun e he => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => weight_nonneg R e)
  exact_mod_cast one_le_weight (by omega) e (Finset.mem_filter.mp he).2

/-- The face links of `Y₀`: internal links whose initial point has a coordinate `0` or `R - 1`. -/
def faceSet (R : ℕ) : Finset (Link (Torus L)) := by
  classical
  exact Finset.univ.filter fun f : Link (Torus L) =>
    InternalY0 R f ∧ ∃ γ, (f.1 γ).val = 0 ∨ (f.1 γ).val = R - 1

theorem card_faceSet_le (R : ℕ) (hRL : R ≤ (L : ℕ)) :
    ((faceSet (L := L) R).card : ℝ) ≤ 32 * (R : ℝ) ^ 3 := by
  classical
  set ψ : Dir → Dir → ℕ → ℝ := fun γ δ v =>
    if δ = γ then (if v < R ∧ (v = 0 ∨ v = R - 1) then 1 else 0) else (if v < R then 1 else 0)
    with hψ
  have hpt : ∀ f : Link (Torus L), f ∈ faceSet R → (1 : ℝ) ≤ ∑ γ, ∏ δ, ψ γ δ (f.1 δ).val := by
    intro f hf
    unfold faceSet at hf
    obtain ⟨⟨hin, _⟩, γ, hγ⟩ := (Finset.mem_filter.mp hf).2
    have hprod : ∏ δ, ψ γ δ (f.1 δ).val = 1 := by
      refine Finset.prod_eq_one fun δ _ => ?_
      simp only [hψ]
      by_cases hδ : δ = γ
      · subst hδ; rw [if_pos rfl, if_pos ⟨hin δ, hγ⟩]
      · simp [hδ, hin δ]
    rw [← hprod]
    exact Finset.single_le_sum (f := fun γ => ∏ δ, ψ γ δ (f.1 δ).val)
      (fun γ _ => Finset.prod_nonneg fun δ _ => by simp only [hψ]; split_ifs <;> norm_num)
      (Finset.mem_univ γ)
  have hsum : ∑ f : Link (Torus L), ∑ γ, ∏ δ, ψ γ δ (f.1 δ).val ≤ 32 * (R : ℝ) ^ 3 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [sum_prod_coord]
    have hA : ∀ γ, ∑ v ∈ Finset.range (L : ℕ), ψ γ γ v ≤ 2 := by
      intro γ
      simp only [hψ, if_true]
      calc ∑ v ∈ Finset.range (L : ℕ), (if v < R ∧ (v = 0 ∨ v = R - 1) then (1 : ℝ) else 0)
          ≤ ∑ v ∈ Finset.range (L : ℕ), ((if v = 0 then (1 : ℝ) else 0) + (if v = R - 1 then 1 else 0)) :=
            Finset.sum_le_sum fun v _ => by split_ifs <;> first | omega | norm_num
        _ ≤ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
            split_ifs <;> norm_num
    have hB : ∀ γ δ, δ ≠ γ → ∑ v ∈ Finset.range (L : ℕ), ψ γ δ v = R := by
      intro γ δ hδ
      simp only [hψ, if_neg hδ]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have : (Finset.range (L : ℕ)).filter (fun v => v < R) = Finset.range R := by
        ext v; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [this, Finset.card_range]
    have hprod : ∀ γ, ∏ δ, ∑ v ∈ Finset.range (L : ℕ), ψ γ δ v ≤ 2 * (R : ℝ) ^ 3 := by
      intro γ
      rw [← prod_ite_dir γ 2 (R : ℝ)]
      refine Finset.prod_le_prod (fun δ _ => Finset.sum_nonneg fun v _ => by
        simp only [hψ]; split_ifs <;> norm_num) fun δ _ => ?_
      by_cases hδ : δ = γ
      · subst hδ; rw [if_pos rfl]; exact hA δ
      · rw [if_neg hδ, hB γ δ hδ]
    calc 4 * ∑ γ, ∏ δ, ∑ v ∈ Finset.range (L : ℕ), ψ γ δ v ≤ 4 * ∑ _γ : Dir, 2 * (R : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ _ => hprod γ) (by norm_num)
      _ = 32 * (R : ℝ) ^ 3 := by simp; ring
  refine le_trans ?_ hsum
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine (Finset.sum_le_sum fun f hf => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ =>
      Finset.sum_nonneg fun γ _ => Finset.prod_nonneg fun δ _ => by
        simp only [hψ]; split_ifs <;> norm_num)
  exact_mod_cast hpt f hf

end YMFlow.M1.Cubes
