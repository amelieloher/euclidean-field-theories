module

public import SigmaModel.Proofs.Mob.ProjectionGram.Recursion

/-! Summing the second-power defects along the selected path, L5328–L5333. -/

public section

open MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobProjectionGramAux

noncomputable section

variable {t w n L : ℕ} [NeZero L]
variable {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
variable {ρ : ℝ → ℝ} {c : ℝ} {B : ℕ → ℝ} {J p : ℕ} {E C : ℝ}
variable (h : PathBounds (L := L) (μ := μ) ρ c B J p E C)
variable {ι : Type} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
private theorem measurable_avg {Ω : Type} [MeasurableSpace Ω]
    (f : ι → Ω → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun q => avg (fun i => f i q)) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ => hf i)

include h in
/-- The Lp bound for the difference of the incoming and outgoing squared lengths. -/
theorem gram_step {k : ℕ} (hkJ : k ≤ J) (hk : k ≠ 0) {a : ι → Site t w}
    {W : ι → Config (Site t w) n → Amb n} (hW : Incoming (L := L) (B := B) (E := E) k a W) :
    eLpNorm (fun q => avg (fun i => ‖childVector (L := L) (ρ := ρ) (c := c)
      (B := B) k a W i q‖ ^ 2) - avg (fun i => ‖W i q‖ ^ 2))
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal
      (C * (1 + meanPower μ (4*p) (fun i q => ‖W i q‖)) * B k ^ (-(2/3 : ℝ))) := by
  let V := childVector (L := L) (ρ := ρ) (c := c) (B := B) k a W
  let l := costNextLevel B k
  let d := L ^ (k-l)
  let D := fun i => cellDefect (L := L) (n := n) 1 ρ c B k (a i)
  have hV := child_incoming h hkJ hk hW
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast h.p_pos
  have hb : 0 < B k := by linarith [h.B_large k hkJ]
  have hpoint (q : Config (Site t w) n) :
      |avg (fun i => ‖V i q‖ ^ 2) - avg (fun i => ‖W i q‖ ^ 2)| ≤
        avg (fun i => ‖W i q‖ ^ 2 * D i q) := by
    rw [avg_prod, ← avg_sub]
    unfold avg
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)) (by positivity)
    have hh := powerDifference_bound (r := 1) (by norm_num)
      (cellDir_norm (L := L) k (a i) q)
      (fun x : MobOffset d => cellDir_norm (L := L) l (childCorner (L := L) l (a i) x) q)
      (h.scale k hkJ hk (a i) q).1 (h.scale k hkJ hk (a i) q).2 (W i q) (hW.tangent i q)
    dsimp [d,l] at hh
    simpa [powerDifference, V, childVector, norm_smul,
      Real.norm_of_nonneg (h.scale k hkJ hk (a i) q).1, D, cellDefect, mul_comm] using hh
  have hmeas : Measurable (fun q => avg (fun i => ‖V i q‖ ^ 2) - avg (fun i => ‖W i q‖ ^ 2)) :=
    (measurable_avg _ fun i => (hV.measurable i).norm.pow_const 2).sub
      (measurable_avg _ fun i => (hW.measurable i).norm.pow_const 2)
  have hnon (q : Config (Site t w) n) : 0 ≤ avg (fun i => ‖W i q‖ ^ 2 * D i q) := by
    unfold avg
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (sq_nonneg _) (defect_nonneg _ _ _ _))
  have hnorm : eLpNorm (fun q => avg (fun i => ‖V i q‖ ^ 2) - avg (fun i => ‖W i q‖ ^ 2))
      (ENNReal.ofReal p) μ ≤
      eLpNorm (fun q => avg (fun i => ‖W i q‖ ^ 2 * D i q)) (ENNReal.ofReal p) μ :=
    eLpNorm_mono_ae hmeas.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (hnon q)]
      exact hpoint q)
  have hholder := CostPathLength.spatial_sq_mul_bound (μ := μ) (p := (p : ℝ)) hp
    (Finset.univ : Finset ι) Finset.univ_nonempty (fun i q => ‖W i q‖) D
    (fun i _ => (hW.measurable i).norm.aestronglyMeasurable)
    (fun i _ => (measurable_cellDefect h.mollifier 1 c B k (a i)).aestronglyMeasurable)
    (fun i _ => h.defect_two k hkJ hk (a i))
  refine hnorm.trans (hholder.trans ?_)
  rw [meanPower_eq_moment (fun i q => ‖W i q‖) (fun _ _ => norm_nonneg _) (fun i =>
      integrable_rpow ((hW.measurable i).norm) (fun _ => norm_nonneg _) (hW.bound hk i)
        (by positivity))]
  let M := meanPower μ (4*p) (fun i q => ‖W i q‖)
  have hM : 0 ≤ M := meanPower_nonneg _ fun _ _ => norm_nonneg _
  change (ENNReal.ofReal M ^ (4 * (p:ℝ))⁻¹) ^ (2:ℕ) *
    ENNReal.ofReal (C * B k ^ (-(2/3 : ℝ))) ≤ _
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (4 * (p:ℝ))⁻¹ * (↑(2:ℕ):ℝ) = (2*(p:ℝ))⁻¹ by push_cast; field_simp; ring,
    ENNReal.ofReal_rpow_of_nonneg hM (by positivity)]
  have hh : M ^ (2*(p:ℝ))⁻¹ ≤ 1 + M := by
    have hpos : 0 < 2*(p:ℝ) := by linarith
    have hexp : (2*(p:ℝ))⁻¹ ≤ 1 := by rw [inv_le_one₀ hpos]; linarith
    by_cases hM' : M ≤ 1
    · exact (by simpa using Real.rpow_le_rpow hM hM' (inv_nonneg.mpr hpos.le) :
        M ^ (2*(p:ℝ))⁻¹ ≤ 1).trans (by linarith)
    · exact ((Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hM') hexp).trans_eq
        (Real.rpow_one _)).trans (by linarith)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ M ^ (2*(p:ℝ))⁻¹)]
  exact ENNReal.ofReal_le_ofReal (by
    change M ^ (2*(p:ℝ))⁻¹ * (C * B k ^ (-(2/3:ℝ))) ≤ C * (1+M) * B k ^ (-(2/3:ℝ))
    have hC := mul_le_mul_of_nonneg_right hh
      (mul_nonneg h.C_nonneg (Real.rpow_nonneg hb.le (-(2/3:ℝ))))
    linarith only [hC, show C * (1+M) * B k ^ (-(2/3:ℝ)) =
      (1+M) * (C * B k ^ (-(2/3:ℝ))) by ring])

@[expose] def relativeSum (B : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((costLevels B k).map fun l => B l ^ (-(1/2 : ℝ))).sum

@[expose] def gramSum (B : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((costLevels B k).map fun l => B l ^ (-(2/3 : ℝ))).sum

theorem selected_sum_nonneg (B : ℕ → ℝ) (k : ℕ) (a : ℝ) (hb : ∀ l ≤ k, 0 ≤ B l) :
    0 ≤ ((costLevels B k).map fun l => B l ^ a).sum := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
  exact Real.rpow_nonneg (hb l (CostAngleSpeed.mem_levels_le hl)) _

include h in
theorem terminal_gram :
    ∀ k ≤ J, ∀ (I : Type) [Fintype I] [Nonempty I] (a : I → Site t w)
      (W : I → Config (Site t w) n → Amb n),
      Incoming (L := L) (B := B) (E := E) k a W →
      eLpNorm (fun q => avg (fun i => ‖terminal (L := L) (ρ := ρ) (c := c) (B := B)
        k a W i q‖ ^ 2) - avg (fun i => ‖W i q‖ ^ 2)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (C * Real.exp (relativeSum B k) *
        (meanPower μ (4*p) (fun i q => ‖W i q‖) + C ^ (3*(2*E*(4*p))+3) + 1) * gramSum B k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkJ I _ _ a W hW
    let K := C ^ (3*(2*E*(4*p))+3)
    let M := meanPower μ (4*p) (fun i q => ‖W i q‖)
    have hK : 0 ≤ K := Real.rpow_nonneg h.C_nonneg _
    have hM : 0 ≤ M := meanPower_nonneg _ fun _ _ => norm_nonneg _
    by_cases hk : k = 0
    · subst k
      have hzero (q : Config (Site t w) n) :=
        terminal_zero (ρ := ρ) (c := c) hW (fun F => ‖F q‖ ^ 2)
      simp_rw [hzero, sub_self]
      simp
    let l := costNextLevel B k
    have hl : l < k := CostAngleSpeed.next_lt hk
    let V := childVector (L := L) (ρ := ρ) (c := c) (B := B) k a W
    let a' := childOrigins (L := L) (B := B) k a
    let M' := meanPower μ (4*p) (fun i q => ‖V i q‖)
    have hM' : 0 ≤ M' := meanPower_nonneg _ fun _ _ => norm_nonneg _
    have hV := child_incoming h hkJ hk hW
    have hrec := ih l hl (hl.le.trans hkJ) _ a' V hV
    have hstep := gram_step h hkJ hk hW
    have hpower := local_recurrence h hkJ hk hW
    have hb := h.B_large k hkJ
    have hb' : 0 < B k := by linarith
    have hrel : 0 ≤ relativeSum B l :=
      selected_sum_nonneg B l _ fun j hj => (zero_le_one.trans
        (h.B_large j (hj.trans (hl.le.trans hkJ))))
    have hgram : 0 ≤ gramSum B l :=
      selected_sum_nonneg B l _ fun j hj => (zero_le_one.trans
        (h.B_large j (hj.trans (hl.le.trans hkJ))))
    have hR : relativeSum B k = B k ^ (-(1/2 : ℝ)) + relativeSum B l := by
      unfold relativeSum; rw [costLevels, dite_eq_right hk]; rfl
    have hS : gramSum B k = B k ^ (-(2/3 : ℝ)) + gramSum B l := by
      unfold gramSum; rw [costLevels, dite_eq_right hk]; rfl
    have hBpow : (B k)⁻¹ ≤ B k ^ (-(1/2 : ℝ)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
    have hMstep : M' + K + 1 ≤ Real.exp (B k ^ (-(1/2 : ℝ))) * (M + K + 1) := by
      have hh := mul_le_mul_of_nonneg_left hBpow hK
      have he := Real.rpow_nonneg hb'.le (-(1/2 : ℝ))
      have h' : M' + K + 1 ≤ (1 + B k ^ (-(1/2 : ℝ))) * (M + K + 1) := by
        change M' ≤ _ at hpower
        change _ ≤ K * _ at hh
        nlinarith only [hpower, hh, he]
      exact h'.trans (mul_le_mul_of_nonneg_right
        (by simpa [add_comm] using Real.add_one_le_exp (B k ^ (-(1/2 : ℝ)))) (by linarith))
    have hexp : 1 ≤ Real.exp (relativeSum B k) := by
      rw [hR]; exact Real.one_le_exp (by positivity)
    have h1 : C * (1+M) * B k ^ (-(2/3 : ℝ)) ≤
        C * Real.exp (relativeSum B k) * (M+K+1) * B k ^ (-(2/3 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hb'.le _)
      exact mul_le_mul (le_mul_of_one_le_right h.C_nonneg hexp)
        (by linarith : 1+M ≤ M+K+1) (by linarith) (by positivity [h.C_nonneg])
    have h2 : C * Real.exp (relativeSum B l) * (M'+K+1) * gramSum B l ≤
        C * Real.exp (relativeSum B k) * (M+K+1) * gramSum B l := by
      rw [hR, Real.exp_add]
      calc
        _ ≤ C * Real.exp (relativeSum B l) *
            (Real.exp (B k ^ (-(1/2 : ℝ))) * (M+K+1)) * gramSum B l := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hMstep (by positivity [h.C_nonneg])) hgram
        _ = _ := by ring
    have he (q : Config (Site t w) n) :=
      terminal_reindex (ρ := ρ) (c := c) hk hW (fun F => ‖F q‖ ^ 2)
    have hsplit :
        (fun q => avg (fun i => ‖terminal (L := L) (ρ := ρ) (c := c) (B := B)
          k a W i q‖ ^ 2) - avg (fun i => ‖W i q‖ ^ 2)) =
        (fun q => avg (fun i => ‖terminal (L := L) (ρ := ρ) (c := c) (B := B)
          l a' V i q‖ ^ 2) - avg (fun i => ‖V i q‖ ^ 2)) +
        (fun q => avg (fun i => ‖V i q‖ ^ 2) - avg (fun i => ‖W i q‖ ^ 2)) := by
      funext q
      rw [he]
      simp only [Pi.add_apply]
      dsimp only [l,a',V]
      ring
    rw [hsplit]
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr (by exact_mod_cast h.p_pos))).trans ?_
    refine (add_le_add (hrec.trans (ENNReal.ofReal_le_ofReal h2))
      (hstep.trans (ENNReal.ofReal_le_ofReal h1))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity [h.C_nonneg]) (by positivity [h.C_nonneg]), hS]
    congr 1
    dsimp [K,M]
    ring

end

end SigmaModel.MobProjectionGramAux
