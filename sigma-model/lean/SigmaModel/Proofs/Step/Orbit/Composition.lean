module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-! Order-sensitive composition for the estimate of derivatives in L1866–L1868. -/

public section

namespace SigmaModel.LiftFlatScore.JetAt

open Filter Set

variable {D E F : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Composition preserves a geometric bound on positive-order derivatives, even when the
geometric ratio is less than one. No bound on the inner value is needed. -/
theorem comp_geometric {r : ℕ} {f : D → E} {g : E → F} {x : D} {a B : ℝ}
    (hf : ContDiffAt ℝ r f x) (hg : JetAt r g (f x) B)
    (hb : ∀ j ≤ r, 0 < j → ‖iteratedFDeriv ℝ j f x‖ ≤ a ^ j) :
    ∀ j ≤ r, ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤ j.factorial * B * a ^ j := by
  have hs := hg.smooth.comp x hf
  obtain ⟨V, hV, hfV⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨W, hW, hgW⟩ := hg.smooth.contDiffOn le_rfl (by simp)
  obtain ⟨O, hOW, hO, hy⟩ := mem_nhds_iff.mp hW
  have hVO : V ∩ f ⁻¹' O ∈ nhds x :=
    inter_mem hV (hf.continuousAt.preimage_mem_nhds (hO.mem_nhds hy))
  obtain ⟨U, hUVO, hU, hx⟩ := mem_nhds_iff.mp hVO
  have hfU := hfV.mono fun y h => (hUVO h).1
  have hgO := hgW.mono hOW
  have hmap : MapsTo f U O := fun y h => (hUVO h).2
  intro j hj
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  have hmain := norm_iteratedFDerivWithin_comp_le hgO hfU hj'
    hO.uniqueDiffOn hU.uniqueDiffOn hmap hx
    (C := B) (D := a) (fun i hi => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn
        (hg.smooth.of_le (by exact_mod_cast hi.trans hj)) hy]
      exact hg.norm_le i (hi.trans hj))
    (fun i hi hir => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
        (hf.of_le (by exact_mod_cast hir.trans hj)) hx]
      exact hb i (hir.trans hj) (by omega))
  rwa [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn (hs.of_le hj') hx] at hmain

/-- An order-dependent estimate for composition, keeping the derivative order of every
block of the chain rule. -/
theorem comp_order_bound {r : ℕ} {f : D → E} {g : E → F} {x : D}
    {A B : ℕ → ℝ} (hf : ContDiffAt ℝ r f x) (hg : ContDiffAt ℝ r g (f x))
    (ha : ∀ j ≤ r, 0 < j → ‖iteratedFDeriv ℝ j f x‖ ≤ A j)
    (hb : ∀ j ≤ r, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ B j) (j : ℕ) (hj : j ≤ r) :
    ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤
      ∑ p : OrderedFinpartition j, B p.length * ∏ i, A (p.partSize i) := by
  classical
  rw [iteratedFDeriv_comp hg hf (by exact_mod_cast hj), FormalMultilinearSeries.taylorComp]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  change ‖p.compAlongOrderedFinpartition (iteratedFDeriv ℝ p.length g (f x))
    (fun i => iteratedFDeriv ℝ (p.partSize i) f x)‖ ≤ _
  exact (p.norm_compAlongOrderedFinpartition_le _ _).trans
    (mul_le_mul (hb _ (p.length_le.trans hj))
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
        ha _ ((p.partSize_le i).trans hj) (p.partSize_pos i)) (by positivity)
      ((norm_nonneg _).trans (hb _ (p.length_le.trans hj))))

/-- Vanishing outer derivatives contribute their missing powers of the scale when
composed with a path having small positive-order derivatives (L1861–L1864). -/
theorem comp_vanishing {r q : ℕ} {f : D → E} {g : E → F} {x : D}
    {a B : ℝ} (hr : r ≤ q)
    (hf : ContDiffAt ℝ r f x) (hg : ContDiffAt ℝ r g (f x))
    (hfa : ∀ j ≤ r, 0 < j → ‖iteratedFDeriv ℝ j f x‖ ≤ a)
    (hgb : ∀ j ≤ r, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ B * a ^ (q - j))
    (j : ℕ) (hj : j ≤ r) :
    ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤
      (Fintype.card (OrderedFinpartition j) : ℝ) * B * a ^ q := by
  refine (comp_order_bound hf hg (A := fun _ => a) hfa hgb j hj).trans_eq ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow (p : OrderedFinpartition j) : q - p.length + p.length = q :=
    Nat.sub_add_cancel (p.length_le.trans (hj.trans hr))
  calc
    _ = ∑ _ : OrderedFinpartition j, B * a ^ q := by
      apply Finset.sum_congr rfl
      intro p _
      rw [mul_assoc, ← pow_add, hpow p]
    _ = _ := by simp [mul_assoc]

end SigmaModel.LiftFlatScore.JetAt
