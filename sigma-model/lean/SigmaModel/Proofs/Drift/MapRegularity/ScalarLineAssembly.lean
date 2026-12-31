module

public import SigmaModel.Proofs.Drift.MapRegularity.FiniteScalarLine

/-!
# Joint scalar estimates uniform over compatible quotients

L2341–2348. The line has a common open interval on which the
Gaussian is defined, and the scalar jet budgets are independent of the quotient.
-/

@[expose] public section

open scoped ENNReal Matrix

namespace SigmaModel.DriftMapRegularity

noncomputable section

theorem scalar_line_assembly {g : StepGrid} {Ag : ℕ → ℝ} (hg : g.IsRegular Ag)
    {F : FormClass} {h ε a R : ℝ} (hh : 0 < h) (hε : 0 < ε) (ha : 0 < a) (hR : 0 ≤ R)
    (hscale : a / g.side ≤ h / 4)
    (hsetup : ∀ κ, IsDriftScalar F h ε κ →
      (∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 0 ≤ formSymbol κ p) ∧
      ∃ C, g.IsCovariance κ C ∧
        ∀ x y, |C x y| ≤ R * Real.exp (-(a / g.side) * euclNorm (y - x)))
    {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧
    ∀ κ κ', IsDriftScalar F h (ε / 2) κ → IsDriftScalar F h (ε / 2) κ' →
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
        [DecidableEq X] [DecidableEq Y]
      (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
      (T T' : DriftTensors d X)
      (_hT : T.K = foldKernel P.lift P.proj (convKer κ))
      (_hT' : T'.K = foldKernel P.lift P.proj (convKer κ'))
      (δ : ℝ) (_hδ : 0 ≤ δ)
      (_hD : driftTensorNorm P.dist (h / 4) (T.entry 2 - T'.entry 2) ≤ ENNReal.ofReal δ)
      (u : ℝ) (_hu : u ∈ Set.Ioo (-r) (1 + r)),
      let C (v : ℝ) : Matrix X X ℝ := (Matrix.of (T.mix T' v).K +
        (driftAverageMatrix g P Q)ᵀ * driftAverageMatrix g P Q)⁻¹
      let Pr (v : ℝ) := C v * (driftAverageMatrix g P Q)ᵀ
      let site := ObsEnergy.blockSiteEquiv hg.lawful hPQ
      (C u).PosSemidef ∧
      (∀ x y, ContDiffAt ℝ n (fun v => C v x y) u) ∧
      (∀ x y, ContDiffAt ℝ n (fun v => Pr v x y) u) ∧
      (∀ j ≤ n, ∀ x y k l, |iteratedDeriv j (fun v => C v (site (x,k)) (site (y,l))) u| ≤
        M * Real.exp (-(a / 4) * Q.dist x y) * δ ^ j) ∧
      (∀ j ≤ n, ∀ x y k, |iteratedDeriv j (fun v => Pr v (site (x,k)) y) u| ≤
        M * Real.exp (-(a / 4) * Q.dist x y) * δ ^ j) := by
  classical
  have hL : (0 : ℝ) < g.side := by exact_mod_cast hg.lawful.side_pos
  let b := a / g.side / 2
  let c := a / g.side / 4
  let R' := R * latticeExpSum b
  let E := latticeExpSum (b - c)
  let M₀ := (n.factorial : ℝ) * max 1 (R' * E) ^ (n + 1) * max 1 E ^ n
  let M := 1 + ∑ k : g.block, ∑ l : g.block, M₀ * Real.exp (c * euclNorm (l.val - k.val))
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hM : 1 ≤ M := by
    dsimp only [M]
    have H : 0 ≤ ∑ k : g.block, ∑ l : g.block,
        M₀ * Real.exp (c * euclNorm (l.val - k.val)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg hM₀ (Real.exp_nonneg _)
    linarith
  have hM' (k l : g.block) : M₀ * Real.exp (c * euclNorm (l.val - k.val)) ≤ M := by
    have h₁ := Finset.single_le_sum (f := fun l : g.block =>
      M₀ * Real.exp (c * euclNorm (l.val - k.val)))
      (fun l _ => mul_nonneg hM₀ (Real.exp_nonneg _)) (Finset.mem_univ l)
    have h₂ := Finset.single_le_sum
      (f := fun k : g.block => ∑ l : g.block, M₀ * Real.exp (c * euclNorm (l.val - k.val)))
      (fun k _ => Finset.sum_nonneg fun l _ => mul_nonneg hM₀ (Real.exp_nonneg _))
      (Finset.mem_univ k)
    exact (h₁.trans h₂).trans (by dsimp only [M]; linarith)
  refine ⟨M, hM, fun κ κ' hκ hκ' => ?_⟩
  obtain ⟨r₀, hr₀, hrange⟩ := scalar_mix_neighbourhood hh hε hκ hκ'
  let r := min r₀ 1
  refine ⟨r, lt_min hr₀ zero_lt_one, min_le_right _ _, ?_⟩
  intro X Y _ _ _ _ _ _ P Q hPQ T T' hT hT' δ hδ hD u hu C Pr site
  have hku : IsDriftScalar F h ε (scalarMix κ κ' u) := hrange u
    ⟨(neg_le_neg (min_le_left r₀ 1)).trans_lt hu.1,
      hu.2.trans_le (add_le_add_right (min_le_left r₀ 1) _)⟩
  obtain ⟨hn, C₀, hC₀, hb⟩ := hsetup _ hku
  obtain ⟨hUnit, hPSD, hbound⟩ := finite_scalar_setup hg hh (div_pos ha hL) hR
    hku hn C₀ hC₀ hb P Q hPQ
  have hK : (T.mix T' u).K = foldKernel P.lift P.proj (convKer (scalarMix κ κ' u)) := by
    funext x y
    rw [fold_conv_mix P κ κ' (scalar_abs_summable hh.le hκ) (scalar_abs_summable hh.le hκ')]
    change (1-u) * T.K x y + u * T'.K x y = _
    rw [hT, hT']
  have hc : 0 < c := by dsimp only [c]; positivity
  have hcb : c < b := by dsimp only [c,b]; linarith [div_pos ha hL]
  have hbh : b ≤ h / 4 := by dsimp only [b]; linarith [div_pos ha hL]
  obtain ⟨hs, hjet⟩ := finite_covariance_line_estimate hg P Q hPQ hd T T'
    hc hcb hbh (mul_nonneg hR (latticeExpSum_nonneg _)) hδ hD u n
    (by rwa [hK]) (by simpa only [hK] using hbound)
  have hcside : c * g.side = a / 4 := by dsimp only [c]; field_simp
  have hjb (j : ℕ) (hj : j ≤ n) (x y : Y) (k l : g.block) :
      |iteratedDeriv j (fun v => C v (site (x,k)) (site (y,l))) u| ≤
        M * Real.exp (-(a / 4) * Q.dist x y) * δ ^ j := by
    have ht := hjet j hj x y k l
    change _ ≤ (M₀ * Real.exp (c * euclNorm (l.val-k.val))) *
      Real.exp (-(c * g.side) * Q.dist x y) * δ ^ j at ht
    rw [hcside] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM' k l)
      (Real.exp_nonneg _)) (pow_nonneg hδ _))
  refine ⟨by dsimp only [C]; rwa [hK], hs, ?_, hjb, ?_⟩
  · exact prediction_line_smooth hg.lawful P Q hPQ C u n hs
  · intro j hj x y k
    have hp := prediction_jet_bound hg P Q hPQ C u (a/4) δ j hδ
      (fun x y => (hs x y).of_le (by exact_mod_cast hj)) (fun _ _ => M)
      (fun _ _ => zero_le_one.trans hM) (hjb j hj) x y k
    simp only [← Finset.sum_mul, ObsEnergy.grid_weight_sum hg, one_mul] at hp
    exact hp

end

end SigmaModel.DriftMapRegularity

