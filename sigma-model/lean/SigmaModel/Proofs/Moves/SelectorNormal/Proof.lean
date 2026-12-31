module

public import SigmaModel.Statements.Moves.Normalization
public import SigmaModel.Proofs.Moves.SelectorNormal.Majorant
public import SigmaModel.Proofs.Moves.SelectorNormal.Mass
public import SigmaModel.Proofs.Moves.SelectorNormal.Quotient
public import SigmaModel.Proofs.Moves.SelectorNormal.Rule

/-!
# CompactSelectorNormalization (P2:L1746–1760)

`M` is a smooth majorant of `max t (mmin / 2)`, chosen from `mmin` alone. The mass is the integral
of the weight over the marks and keeps its jet bounds. On unit configurations the mass lies in
`[0, C]`, so the jets of `1 / M` which enter are bounded in terms of `mmin` and `C`. A ninth
derivative then costs `(C b ^ C) ^ 11`.
-/

public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel

private theorem CompactSelectorNormalization.smoothBound_weaken {Z : Type*} [Fintype Z] {n m : ℕ}
    {F : Config Z n → ℝ} {B B' : ℝ} (h : smoothBound F m B) (hB : B ≤ B') : smoothBound F m B' :=
  ⟨h.1, fun q k hk => (h.2 q k hk).trans hB⟩

open CompactSelectorNormalization (smoothBound_weaken) in
theorem CompactSelectorNormalization.proof : CompactSelectorNormalization.Stmt := by
  intro mmin C hmmin hC
  obtain ⟨M, hM, hMlow, hMeq⟩ := CompactSelectorNormalization.exists_majorant mmin hmmin
  have hMhalf : ∀ t, mmin / 2 ≤ M t := fun t => (le_max_right _ _).trans (hMlow t)
  have hMpos : ∀ t, 0 < M t := fun t => (half_pos hmmin).trans_le (hMhalf t)
  have hR : ContDiff ℝ (⊤ : ℕ∞) fun t => (M t)⁻¹ := hM.inv fun t => (hMpos t).ne'
  have hK := CompactSelectorNormalization.exists_jet_bound_Icc hR 0 C
  obtain ⟨K, hK0, hK9⟩ := hK 9
  set L : ℝ := 1 + 2 ^ 18 * (Nat.factorial 9 : ℝ) * K * C ^ 11 with hL
  set C' : ℝ := max (max (2 * C / mmin) (11 * C)) (max L 1) with hC'
  have hC'fail : 2 * C / mmin ≤ C' := (le_max_left _ _).trans (le_max_left _ _)
  have hC'exp : 11 * C ≤ C' := (le_max_right _ _).trans (le_max_left _ _)
  have hC'L : L ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hC'1 : 1 ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M, C', hC'1, hM, hMlow, hMeq, ?_⟩
  intro X Y B _ _ _ block obs n j P b hb hsel hweight hratio
  have hsel' := hsel
  obtain ⟨-, hprob, -, -, hfmeas, -, -, -, hfnn⟩ := hsel
  obtain ⟨-, hfle, hf9, hfall⟩ := hweight
  obtain ⟨hP9, hPall, hPcont⟩ := hratio
  -- the data on spin configurations
  set f : j.Mark → Config (X ⊕ Y) n → ℝ := fun mark q => j.fail (splitState q, mark) with hf
  set μ : Config (X ⊕ Y) n → ℝ := fun q => j.mass (splitState q) with hμ
  set Q : ℝ → Config (X ⊕ Y) n → ℝ := fun θ => P θ ∘ splitState with hQ
  have := hprob
  have hfm : ∀ q, Measurable fun mark => f mark q := fun q =>
    hfmeas.comp measurable_prodMk_left
  have hmass : ∀ (m : ℕ) (A : ℝ), (∀ mark, smoothBound (f mark) m A) → smoothBound μ m A :=
    fun m A h => CompactSelectorNormalization.smoothBound_integral j.reference f hfm hfall m A h
  have hint : ∀ r, Integrable (fun mark => j.fail (r, mark)) j.reference := fun r => by
    refine Integrable.of_bound (hfmeas.comp measurable_prodMk_left).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun mark => ?_)
    rw [Real.norm_of_nonneg (hfnn _)]
    exact hfle r mark
  have hm0 : ∀ r, 0 ≤ j.mass r := fun r => integral_nonneg fun mark => hfnn _
  have hmC : ∀ r, j.mass r ≤ C := fun r => by
    refine (integral_mono (hint r) (integrable_const C) fun mark => hfle r mark).trans_eq ?_
    simp
  have hP01 : ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ r, 0 ≤ P θ r ∧ P θ r ≤ 1 :=
    fun θ hθ => (hP9 θ hθ).1
  -- smoothness and jets of the normalised weights
  have hquot : ∀ (m : ℕ) (A Km : ℝ), 1 ≤ A → (∀ i ≤ m, ∀ t ∈ Set.Icc (0 : ℝ) C,
      ‖iteratedFDeriv ℝ i (fun t => (M t)⁻¹) t‖ ≤ Km) →
      ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2, smoothBound (Q θ) m A →
      ∀ g : Config (X ⊕ Y) n → ℝ, smoothBound g m A → smoothBound μ m A →
      smoothBound (fun q => (1 - Q θ q) * g q / M (μ q)) m
        (2 ^ m * A * (2 ^ m * A * (m.factorial * Km * A ^ m))) :=
    fun m A Km hA hKm θ hθ hQθ g hg hμθ =>
      CompactSelectorNormalization.smoothBound_quot hA hQθ hg hμθ (fun q => hP01 θ hθ _) hR
        (fun q i hi => hKm i hi _ ⟨hm0 _, hmC _⟩)
  have hbounds : ∀ m : ℕ, ∃ E : ℝ, ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2,
      smoothBound (fun q => 1 - (1 - Q θ q) * μ q / M (μ q)) m E ∧
        ∀ mark, smoothBound (fun q => (1 - Q θ q) * f mark q / M (μ q)) m E := by
    intro m
    obtain ⟨Dp, hDp⟩ := hPall m
    obtain ⟨Df, hDf⟩ := hfall m
    obtain ⟨Km, -, hKm⟩ := hK m
    set A : ℝ := max 1 (max Dp Df) with hAdef
    set E : ℝ := 2 ^ m * A * (2 ^ m * A * (m.factorial * Km * A ^ m)) with hE
    have hA : 1 ≤ A := le_max_left _ _
    have hfA : ∀ mark, smoothBound (f mark) m A := fun mark =>
      smoothBound_weaken (hDf mark) ((le_max_right _ _).trans (le_max_right _ _))
    have hμA := hmass m A hfA
    refine ⟨1 + E, fun θ hθ => ?_⟩
    have hQA : smoothBound (Q θ) m A :=
      smoothBound_weaken (hDp θ hθ) ((le_max_left _ _).trans (le_max_right _ _))
    refine ⟨CompactSelectorNormalization.smoothBound_one_sub
      (hquot m A Km hA hKm θ hθ hQA μ hμA hμA), fun mark => ?_⟩
    exact smoothBound_weaken (hquot m A Km hA hKm θ hθ hQA _ (hfA mark) hμA)
      (le_add_of_nonneg_left zero_le_one)
  have hcont : (j.normalised M P).ContinuousJets := by
    refine ⟨hbounds, fun m r => ?_⟩
    have hQs : ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2, ContDiffOn ℝ (⊤ : ℕ∞)
        (normalizedExtension (Q θ)) (ambientChart Set.univ) := fun θ hθ => (hP9 θ hθ).2.1
    have hfs : ∀ mark, ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (f mark))
        (ambientChart Set.univ) := fun mark => (hf9 mark).1
    have hμs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension μ) (ambientChart Set.univ) :=
      (hmass 9 _ hf9).1
    have hq : ∀ g : Config (X ⊕ Y) n → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension g) (ambientChart Set.univ) →
        ∀ i : ℕ, ContinuousOn (fun θ => iteratedFDeriv ℝ i
          (normalizedExtension fun q => (1 - Q θ q) * g q / M (μ q))
          (fun x => (r x : Amb n))) (Set.Icc (1 / 2 : ℝ) 2) := fun g hg i =>
      CompactSelectorNormalization.continuousOn_jet_quot hQs hg hμs hR r
        (fun k => hPcont k r) i
    refine ⟨?_, fun mark => hq _ (hfs mark) m⟩
    refine CompactSelectorNormalization.continuousOn_jet_one_sub
      (F := fun θ q => (1 - Q θ q) * μ q / M (μ q)) (fun θ hθ => ?_) r m (hq μ hμs m)
    obtain ⟨Dp, hDp⟩ := hPall 0
    obtain ⟨Df, hDf⟩ := hfall 0
    set A : ℝ := max 1 (max Dp Df) with hAdef
    have hA : 1 ≤ A := le_max_left _ _
    have hμA := hmass 0 A fun mark =>
      smoothBound_weaken (hDf mark) ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨K0, -, hK0'⟩ := hK 0
    exact (hquot 0 A K0 hA hK0' θ hθ
      (smoothBound_weaken (hDp θ hθ) ((le_max_left _ _).trans (le_max_right _ _)))
      μ hμA hμA).1
  refine ⟨hcont, fun θ hθ => ⟨?_, ?_⟩⟩
  · -- the normalised rule is a probability rule
    refine CompactSelectorNormalization.normalised_normalized hsel' (half_pos hmmin) hfle
      hM.continuous hMlow P θ ?_ (hP01 θ hθ)
    exact CompactSelectorNormalization.measurable_of_smooth (hP9 θ hθ).2.1
  · -- the weight bounds
    have hbC : 1 ≤ b ^ C := Real.one_le_rpow hb (zero_le_one.trans hC)
    set A : ℝ := C * b ^ C with hAdef
    have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hC hbC
    set E : ℝ := 2 ^ 9 * A * (2 ^ 9 * A * ((Nat.factorial 9 : ℝ) * K * A ^ 9)) with hE
    have hpow : (b ^ C) ^ 11 = b ^ (11 * C) := by
      rw [← Real.rpow_mul_natCast (zero_le_one.trans hb), mul_comm]
      norm_num
    have hEeq : E = 2 ^ 18 * (Nat.factorial 9 : ℝ) * K * C ^ 11 * b ^ (11 * C) := by
      rw [← hpow, hE, hAdef]
      ring
    have hEC : 1 + E ≤ C' * b ^ C' := by
      have h1 : 1 ≤ b ^ (11 * C) := Real.one_le_rpow hb (by linarith)
      have h2 : 1 + E ≤ L * b ^ (11 * C) := by
        rw [hL, hEeq, add_mul, one_mul]
        exact add_le_add h1 le_rfl
      exact h2.trans (mul_le_mul hC'L (Real.rpow_le_rpow_of_exponent_le hb hC'exp)
        (zero_le_one.trans h1) (zero_le_one.trans hC'1))
    have hfA : ∀ mark, smoothBound (f mark) 9 A := hf9
    have hμA := hmass 9 A hfA
    have hQA : smoothBound (Q θ) 9 A := (hP9 θ hθ).2
    refine ⟨?_, fun r mark => ?_, fun mark => ?_, fun k => ?_⟩
    · exact smoothBound_weaken (CompactSelectorNormalization.smoothBound_one_sub
        (hquot 9 A K hA hK9 θ hθ hQA μ hμA hμA)) hEC
    · have hp := hP01 θ hθ r
      have h1 : (1 - P θ r) * j.fail (r, mark) ≤ C :=
        (mul_le_of_le_one_left (hfnn _) (by linarith [hp.1])).trans (hfle r mark)
      refine le_trans (b := C / (mmin / 2)) ?_ ?_
      · exact div_le_div₀ (zero_le_one.trans hC) h1 (half_pos hmmin) (hMhalf _)
      · rw [div_div_eq_mul_div, mul_comm C 2]
        exact hC'fail
    · exact smoothBound_weaken (hquot 9 A K hA hK9 θ hθ hQA _ (hfA mark) hμA)
        ((le_add_of_nonneg_left zero_le_one).trans hEC)
    · obtain ⟨E', hE'⟩ := hbounds k
      exact ⟨E', (hE' θ hθ).2⟩

end SigmaModel
