module

public import SigmaModel.Statements.Stiff.RuleRaise

/-!
# u.clk.history-input: the rule properties at larger constants
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel

private theorem ball_subset {R : ℕ} (x : Site R R) {r r' : ℕ} (h : r ≤ r') :
    ball x r ⊆ ball x r' := by
  intro y hy
  unfold ball SigmaModel.square at hy ⊢
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hk
  refine Finset.mem_image.mpr ⟨(k.1 + (r' - r), k.2 + (r' - r)), ?_, ?_⟩
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega
  · have e : ((r' - r : ℕ) : ZMod R) = (r' : ZMod R) - (r : ZMod R) := Nat.cast_sub h
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Nat.cast_add,
      e] <;> ring

theorem RuleRaise.proof : RuleRaise.Stmt := by
  intro J _ _ R _ C' hC'
  let cap : ℕ := ⌈C' * Fintype.card (Site R R)⌉₊
  let A : ℝ := ∑ _j : J, (1 + C' * ((Fintype.card J : ℝ) * C'))
  let budget : ℕ := ⌈A⌉₊ + ∑ _j : J, 2 * cap * Fintype.card J
  refine ⟨budget, cap, ?_⟩
  intro X Y _ _ _ _ n d C c₀ cpath P h hs c₀' cpath' P' hC hP hc₀ hc hp hpc
  have hC1 : 1 ≤ C := h.positive.1
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  have hb : 1 ≤ d.b := h.positive.2.1
  have hlog : 1 ≤ 1 + Real.log d.b := le_add_of_nonneg_right (Real.log_nonneg hb)
  have hL : logarithmic C P d.b ≤ logarithmic C' P' d.b :=
    mul_le_mul hC (pow_le_pow_right₀ hlog hP) (pow_nonneg (le_trans zero_le_one hlog) _)
      (le_trans hC0 hC)
  have hpow : C * d.b ^ P ≤ C' * d.b ^ P' :=
    mul_le_mul hC (pow_le_pow_right₀ hb hP) (pow_nonneg (le_trans zero_le_one hb) _)
      (le_trans hC0 hC)
  refine ⟨?_, ?_⟩
  · exact
      { positive := ⟨le_trans hC1 hC, hb, hc₀, hp⟩
        domains := h.domains
        energy := h.energy
        normalizer := h.normalizer
        normalized := h.normalized
        locality := h.locality
        markCompact := h.markCompact
        failBound := fun j r mark => (h.failBound j r mark).trans hC
        patch := fun j => (h.patch j).trans (ball_subset (d.rules j).centre (Nat.ceil_mono hL))
        overlap := fun x => (h.overlap x).trans hC
        labelsAt := fun x => (h.labelsAt x).trans hC
        moving := fun j => ⟨(h.moving j).1, (h.moving j).2.trans hC⟩
        blockSize := fun x => (h.blockSize x).trans hC
        fineCutoff := h.fineCutoff
        cutoffCount := fun j => (h.cutoffCount j).trans hC
        cutoffLocal := h.cutoffLocal
        cutoff := h.cutoff
        cutoffCentre := h.cutoffCentre
        cutoffPatch := h.cutoffPatch
        outputCutoffs := h.outputCutoffs
        passOutput := h.passOutput
        blockMap := h.blockMap
        jacobian := fun j mark => ⟨(h.jacobian j mark).1, (h.jacobian j mark).2.1,
          fun r => ⟨((h.jacobian j mark).2.2 r).1, ((h.jacobian j mark).2.2 r).2.trans hC⟩⟩
        jacLocal := h.jacLocal
        descent := fun j mark r hr hch =>
          let k := h.descent j mark r hr hch
          ⟨k.1, k.2.1, k.2.2.trans (neg_le_neg hc)⟩
        compactPreimages := h.compactPreimages
        path := fun hh j mark r hr hch => by
          obtain ⟨k1, k2, k3⟩ := h.path hh j mark r hr hch
          refine ⟨k1, k2, fun s hs0 hs1 => ?_⟩
          obtain ⟨l1, l2, l3⟩ := k3 s hs0 hs1
          refine ⟨l1, l2, l3.trans ?_⟩
          exact sub_le_sub
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC (Real.sqrt_nonneg _)) hs0)
            (mul_le_mul_of_nonneg_right hpc (sq_nonneg _))
        pathLocal := h.pathLocal
        pathSpeed := fun hh j mark r s t h1 h2 h3 h4 z =>
          (h.pathSpeed hh j mark r s t h1 h2 h3 h4 z).trans
            (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
        pathJacobian := fun hh j mark s h1 h2 => by
          obtain ⟨k1, k2⟩ := h.pathJacobian hh j mark s h1 h2
          exact ⟨k1, fun r => ⟨(k2 r).1, (k2 r).2.trans hC⟩⟩
        noiseMonotone := h.noiseMonotone
        runCount := fun r hr word hw =>
          let k := h.runCount r hr word hw
          ⟨k.1, fun x => (k.2 x).trans hC⟩
        pathRunning := h.pathRunning
        cap := by
          have hcard (j : J) : (neighbours d.rules j).card ≤ Fintype.card J :=
            Finset.card_le_univ _
          refine ⟨Nat.le_ceil _, ?_, fun j => ?_⟩
          · refine le_trans (le_trans ?_ (Nat.le_ceil A))
              (Nat.cast_le.mpr (Nat.le_add_right _ _))
            refine Finset.sum_le_sum fun j _ => add_le_add le_rfl
              (mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one hC'))
            refine le_trans (Finset.sum_le_card_nsmul _ _ C'
              (fun k _ => (h.moving k).2.trans hC)) ?_
            rw [nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard j))
              (le_trans zero_le_one hC')
          · change 2 * cap * (neighbours d.rules j).card ≤ budget
            refine le_trans (Nat.mul_le_mul le_rfl (hcard j)) (le_trans ?_ (Nat.le_add_left _ _))
            exact Finset.single_le_sum (f := fun _ : J => 2 * cap * Fintype.card J)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j) }
  · exact
      { factors := hs.factors
        jacMeasurable := hs.jacMeasurable
        maps := hs.maps
        quantitative := fun m I v r h1 h9 hv => by
          obtain ⟨k1, k2⟩ := hs.quantitative m I v r h1 h9 hv
          exact ⟨fun z => (k1 z).trans hpow, fun j mark =>
            ⟨(k2 j mark).1.trans hpow, (k2 j mark).2.1.trans hpow, (k2 j mark).2.2.trans hC⟩⟩
        mapBound := fun m I v r h1 h10 hv j mark z =>
          let k := hs.mapBound m I v r h1 h10 hv j mark z
          ⟨k.1.trans hC, k.2.trans hC⟩
        allOrders := hs.allOrders }

end SigmaModel
