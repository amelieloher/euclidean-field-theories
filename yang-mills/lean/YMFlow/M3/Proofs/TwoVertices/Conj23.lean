module

public import YMFlow.M3.Proofs.TwoVertices.Bounds

/-!
# l.twovertices, helper: the sums `cellSum0` converge absolutely

On the configurations of cell point `0`, `|p V₀ Π|s|⟨e, c⟩|` is at most `(1+d)^P K e^{-cd} M³`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

/-- `|p V₀|` is summable on the configurations of cell point `0`. -/
theorem summable_pV (hb : 1 ≤ b) (X : Lie N) {k : ℕ} {V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ} {Cv cv C₀ : ℝ}
    (hcv : 0 < cv)
    (hV : ∀ cfg (j : Fin 3), |taylorCoeff j (vertexFrame b X V cfg)| ≤ Cv * Real.exp (-(cv * cfgDist b cfg)))
    {p : (Fin (k + 3) → JSlot N) → ℝ} (hp : ∀ c, |p c| ≤ (1 + cfgDist b c) ^ C₀) {G : (Fin (k + 3) → JSlot N) → ℝ}
    {Mg : ℝ} (hG : ∀ c, |G c| ≤ Mg) :
    Summable fun c : Cfg0 N b (k + 2) => p c.1 * V c.1 0 * G c.1 := by
  obtain ⟨Ce, hCe0, hCe⟩ := poly_exp_le ⌈max C₀ 0⌉₊ hcv
  obtain ⟨M, hs, -⟩ := count_cfg (N := N) hb (k + 2) (a := cv / 2) (by positivity)
  have hV' : ∀ cfg (j : Fin 3), |taylorCoeff j (vertexFrame b X V cfg)| ≤ max Cv 0 * Real.exp (-(cv * cfgDist b cfg)) :=
    fun cfg j => (hV cfg j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  have hK : 0 ≤ KV N X k * max Cv 0 := mul_nonneg (KV_nonneg X k) (le_max_right _ _)
  refine Summable.of_norm_bounded (hs.mul_left (KV N X k * max Cv 0 * Ce * max Mg 0)) fun c => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have d0 := cfgDist_nonneg (b := b) c.1
  have h1 := vertex_raw_le X V hV' c.1 0
  simp only [Fin.val_zero, pow_zero, mul_one] at h1
  have h2 : |p c.1| ≤ (1 + cfgDist b c.1) ^ ⌈max C₀ 0⌉₊ := (hp c.1).trans (rpow_le_natpow (by linarith))
  have h3 : |G c.1| ≤ max Mg 0 := (hG c.1).trans (le_max_left _ _)
  have h4 := hCe _ d0
  calc |p c.1| * |V c.1 0| * |G c.1|
      ≤ (1 + cfgDist b c.1) ^ ⌈max C₀ 0⌉₊ * (KV N X k * max Cv 0 * Real.exp (-(cv * cfgDist b c.1))) *
          max Mg 0 := by gcongr
    _ = KV N X k * max Cv 0 * max Mg 0 * ((1 + cfgDist b c.1) ^ ⌈max C₀ 0⌉₊ * Real.exp (-(cv * cfgDist b c.1))) := by
        ring
    _ ≤ KV N X k * max Cv 0 * max Mg 0 * (Ce * Real.exp (-(cv / 2 * cfgDist b c.1))) := by
        gcongr
    _ = _ := by ring

/-- **The sums `cellSum0` converge absolutely.** -/
theorem summable_cell (hb : 1 ≤ b) (X : Lie N) {k : ℕ} {V : ℝ → (Fin (k + 3) → JSlot N) → Fin 3 → ℝ}
    (hV : IsVertex b X V) {C₀ : ℝ} (p : ℝ → (Fin (k + 3) → JSlot N) → ℝ)
    (hp : ∀ R c, 2 ≤ R → |p R c| ≤ (1 + cfgDist b c) ^ C₀) :
    ∀ R : ℝ, 2 ≤ R → ∀ c, Summable fun cfg => |TwoVertices.cellSum0Summand b (V R) (p R) c cfg| := by
  obtain ⟨-, -, Cv, cv, hcv, hV'⟩ := hV
  intro R hR c
  set Mc : ℝ := 1 + ∑ a, ∑ o, ‖c a o‖
  have hMc : ∀ a o, ‖c a o‖ ≤ Mc := by
    intro a o
    have h1 : ‖c a o‖ ≤ ∑ o, ‖c a o‖ := Finset.single_le_sum (f := fun o => ‖c a o‖)
      (fun o _ => norm_nonneg _) (Finset.mem_univ o)
    have h2 : ∑ o, ‖c a o‖ ≤ ∑ a, ∑ o, ‖c a o‖ := Finset.single_le_sum (f := fun a => ∑ o, ‖c a o‖)
      (fun a _ => Finset.sum_nonneg fun o _ => norm_nonneg _) (Finset.mem_univ a)
    linarith
  set G : (Fin (k + 3) → JSlot N) → ℝ := fun cfg => ∏ a : Fin 3, sLen b (cfg (Fin.castLE (by omega) a)).1 *
      inner ℝ (lieBasis N (cfg (Fin.castLE (by omega) a)).2) (c a (sDir (cfg (Fin.castLE (by omega) a)).1))
  have hG : ∀ cfg, |G cfg| ≤ Mc ^ 3 := by
    intro cfg
    simp only [G]
    rw [Finset.abs_prod]
    have : ∏ a : Fin 3, Mc = Mc ^ 3 := by simp
    rw [← this]
    refine Finset.prod_le_prod (fun a _ => abs_nonneg _) fun a _ => ?_
    rw [abs_mul]
    have e1 : |sLen b (cfg (Fin.castLE (by omega) a)).1| ≤ 1 := by
      rw [abs_of_nonneg (sLen_nonneg _)]; exact sLen_le_one hb _
    have e2 := abs_real_inner_le_norm (lieBasis N (cfg (Fin.castLE (by omega) a)).2)
      (c a (sDir (cfg (Fin.castLE (by omega) a)).1))
    rw [(lieBasis N).orthonormal.1, one_mul] at e2
    calc _ ≤ 1 * Mc := mul_le_mul e1 (e2.trans (hMc _ _)) (abs_nonneg _) zero_le_one
      _ = Mc := one_mul _
  have hs := summable_pV hb X hcv (hV' R hR) (hp R · hR) hG
  refine ((Subtype.val_injective (p := fun cfg : Fin (k + 3) → JSlot N => sCellPt b (cfg 0).1 = 0)).summable_iff
    (f := fun cfg =>
    |TwoVertices.cellSum0Summand b (V R) (p R) c cfg|) fun cfg hcfg => ?_).mp ?_
  · have h : sCellPt b (cfg 0).1 ≠ 0 := fun h => hcfg ⟨⟨cfg, h⟩, rfl⟩
    simp only [TwoVertices.cellSum0Summand, if_neg h, abs_zero]
  · refine hs.abs.congr fun c' => ?_
    simp only [Function.comp_apply, TwoVertices.cellSum0Summand, if_pos c'.2, G]

end YMFlow.M3.Proofs.TwoVertices
