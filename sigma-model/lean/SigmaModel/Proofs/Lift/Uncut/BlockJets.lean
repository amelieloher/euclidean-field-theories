module

public import SigmaModel.Proofs.Lift.Uncut.TraceJets
public import SigmaModel.Proofs.Lift.Growth.Action

/-! Bounds on the local block cost and its normalized ambient jets,
L3892, L4005 and L4016 (LiftUncutSmooth). -/

public section

namespace SigmaModel.LiftUncutSmoothProof

open Bg LocDerivative LiftFlatScore LiftGrowth MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

private theorem normalizer_bounds {n : ℕ} (hn : 0 < n) (b : ℝ) (hb : 0 ≤ b)
    (e : Sph n) : Real.exp (-2 * b) ≤ normalizer b e ∧ normalizer b e ≤ 1 := by
  let := isProbabilityMeasure_sphUnif hn
  let f : Sph n → ℝ := fun v => Real.exp (-b * ‖(v : Amb n) - e‖ ^ 2 / 2)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hi := hf.integrable_of_hasCompactSupport (μ := sphUnif n)
    (HasCompactSupport.of_compactSpace f)
  have hbound (v : Sph n) : Real.exp (-2 * b) ≤ f v ∧ f v ≤ 1 := by
    have hn : ‖(v : Amb n) - e‖ ≤ 2 := (norm_sub_le _ _).trans (by norm_num)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    refine ⟨Real.exp_le_exp.mpr ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hsq hb]
    · rw [← Real.exp_zero, Real.exp_le_exp]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hb) (sq_nonneg _)) (by norm_num)
  constructor
  · simpa [normalizer, f] using integral_mono (integrable_const (Real.exp (-2*b))) hi
      (fun v => (hbound v).1)
  · simpa [normalizer, f] using integral_mono hi (integrable_const (1 : ℝ))
      (fun v => (hbound v).2)

private theorem noise_bounds {n : ℕ} (hn : 0 < n) (b : ℝ) (hb : 0 ≤ b) (e : Sph n) :
    Real.exp (-b) ≤ noiseScale b e ∧ noiseScale b e ≤ Real.exp b := by
  obtain ⟨hl, hu⟩ := normalizer_bounds hn b hb e
  have hpos := (Real.exp_pos _).trans_le hl
  unfold noiseScale
  refine ⟨(le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_⟩
  · simpa using mul_le_mul_of_nonneg_left hu (Real.exp_pos (-b)).le
  · calc
      Real.exp (-b) = Real.exp b * Real.exp (-2*b) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le

/-- The absolute value of the log block density is at most twice the strength. -/
theorem blockLog_value {n : ℕ} (hn : 0 < n) {g : StepGrid} {A : ℕ → ℝ}
    (hg : g.IsRegular A) (b : ℝ) (hb : 0 ≤ b) (q : Config (g.block ⊕ Unit) n) :
    |blockLog g b (ambientConfig q)| ≤ 2 * b := by
  classical
  let e := q (.inr ())
  let s : Lattice → Amb n := fun k => if h : k ∈ g.block then q (.inl ⟨k,h⟩) else 0
  let v := (e : Amb n)
  let m := LocDerivative.meanDir (g.mean s)
  let t := selector ‖g.mean s‖
  have he (u : Amb n) (hu : ‖u‖ ≤ 1) :
      Real.exp (-b) ≤ Real.exp (b * inner ℝ v u) ∧
        Real.exp (b * inner ℝ v u) ≤ Real.exp b := by
    have h := (abs_real_inner_le_norm v u).trans (by simpa [v, e] using hu)
    rw [abs_le] at h
    exact ⟨Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h.1 hb]),
      Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_left h.2 hb)⟩
  have hs (k : Lattice) (hk : k ∈ g.block) : ‖s k‖ = 1 := by simp [s,hk]
  have hm := he m (norm_meanDir_le _)
  let N := ∑ k ∈ g.block, g.weight k * Real.exp (b * inner ℝ v (s k))
  have hN : Real.exp (-b) ≤ N ∧ N ≤ Real.exp b := by
    constructor
    · calc
        _ = ∑ k ∈ g.block, g.weight k * Real.exp (-b) := by
          rw [← Finset.sum_mul, weight_sum hg, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          (he (s k) (hs k hk).le).1 (weight_nonneg hg k)
    · calc
        _ ≤ ∑ k ∈ g.block, g.weight k * Real.exp b := Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (he _ (hs k hk).le).2 (weight_nonneg hg k)
        _ = _ := by rw [← Finset.sum_mul, weight_sum hg, one_mul]
  have ht := SelectorFlatDeriv.proof.2.1 ‖g.mean s‖
  let Z := t * Real.exp (b * inner ℝ v m) + (1-t) * N
  have hZ : Real.exp (-b) ≤ Z ∧ Z ≤ Real.exp b := by
    constructor
    · calc
        _ = t * Real.exp (-b) + (1-t) * Real.exp (-b) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hm.1 ht.1)
          (mul_le_mul_of_nonneg_left hN.1 (sub_nonneg.mpr ht.2))
    · calc
        _ ≤ t * Real.exp b + (1-t) * Real.exp b :=
          add_le_add (mul_le_mul_of_nonneg_left hm.2 ht.1)
            (mul_le_mul_of_nonneg_left hN.2 (sub_nonneg.mpr ht.2))
        _ = _ := by ring
  have hq : blockLog g b (ambientConfig q) = Real.log (noiseScale b e * Z) := by
    unfold blockLog
    congr 1
    exact blockKernel_eq_branches g b e s hs v (by simp [v]) 
      (fun z hz => ite_eq_left hz)
  obtain ⟨hnl, hnu⟩ := noise_bounds hn b hb e
  have hnpos := (Real.exp_pos _).trans_le hnl
  have hZpos := (Real.exp_pos _).trans_le hZ.1
  rw [hq, abs_le]
  constructor
  · rw [← Real.log_exp (- (2*b))]
    apply Real.log_le_log (Real.exp_pos _)
    rw [show -(2*b) = -b + -b by ring, Real.exp_add]
    exact mul_le_mul hnl hZ.1 (Real.exp_pos _).le hnpos.le
  · rw [← Real.log_exp (2*b)]
    apply Real.log_le_log (mul_pos hnpos hZpos)
    rw [show 2*b = b+b by ring, Real.exp_add]
    exact mul_le_mul hnu hZ.2 hZpos.le (Real.exp_pos _).le

/-- The normalized block log density has controlled ambient jets at all spin inputs. -/
theorem blockLog_jets (n r : ℕ) (hn : 3 ≤ n) (A : ℕ → ℝ) :
    ∃ E : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ (g : StepGrid) (b : ℝ), g.IsRegular A → 1 ≤ b →
      ∀ q : Config (g.block ⊕ Unit) n,
        JetAt r (blockLog g b ∘ Tools.normalizeSpinField) (ambientConfig q)
          (K * b ^ E * (1 + (Fintype.card (g.block ⊕ Unit) : ℝ)) ^ r) := by
  classical
  obtain ⟨C, hC, hnorm⟩ := Tools.normalized_trace_jet n r
  choose E K hK hk using fun j : ℕ => LocBlockDerivative.proof n hn A (j+1) (by omega)
  let E₀ := 1 + ∑ j ∈ Finset.range r, E j
  let K₀ := 2 + ∑ j ∈ Finset.range r, K j
  have hK₀ : 0 < K₀ := add_pos_of_pos_of_nonneg (by norm_num)
    (Finset.sum_nonneg fun j _ => (hK j).le)
  refine ⟨E₀, K₀ * C ^ r, by positivity, ?_⟩
  intro g b hg hb q
  have hs := (BlockKernel.proof n g A b (by omega) hg (by linarith)).1.comp
    (show ContDiff ℝ (⊤ : ENat) (fun v : (g.block ⊕ Unit) → Amb n =>
      ((fun k : g.block => v (.inl k)), v (.inr ()))) from
      (contDiff_pi.mpr fun _ => by fun_prop).prodMk (by fun_prop))
  have hF : ContDiff ℝ (⊤ : ENat) (blockLog (n := n) g b) :=
    hs.log fun v => (blockKernel_pos (by omega : 0 < n) hg b _ _).ne'
  have h := hnorm (blockLog g b) hF q (K₀ * b ^ E₀) (by positivity) ?_
  · refine h.mono ?_
    rw [mul_pow]
    ring_nf
    exact le_rfl
  · intro w hw hl
    rw [Real.norm_eq_abs]
    cases hlen : w.length with
    | zero =>
      have hnil := List.length_eq_zero_iff.mp hlen
      rw [hnil]
      refine (blockLog_value (by omega : 0 < n) hg b (by linarith) q).trans ?_
      have hK₂ : (2 : ℝ) ≤ K₀ :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hK j).le)
      simpa only [pow_one] using mul_le_mul hK₂
        (pow_le_pow_right₀ hb (show 1 ≤ E₀ by dsimp [E₀]; omega)) (by linarith) hK₀.le
    | succ j =>
      have hj : j ∈ Finset.range r := Finset.mem_range.mpr (by omega)
      rw [← word_trace w hw q hF]
      have hh := hk j g b hg hb w hlen hw q
      change |locWordDeriv w (fun p => blockLog g b (ambientConfig p)) q| ≤ _
      refine hh.trans ?_
      have he : E j ≤ E₀ := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj).trans
        (by dsimp [E₀]; omega)
      have hKK : K j ≤ K₀ := (Finset.single_le_sum (fun i _ => (hK i).le) hj).trans
        (le_add_of_nonneg_left (by norm_num))
      gcongr

end

end SigmaModel.LiftUncutSmoothProof
