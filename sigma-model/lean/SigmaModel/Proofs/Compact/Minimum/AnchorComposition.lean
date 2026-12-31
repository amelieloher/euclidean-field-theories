module

public import SigmaModel.Proofs.Compact.Minimum.Composition

/-!
# Composing an anchored readout with an implicit root (P2:L1053).
-/

public section

open scoped ENat

namespace SigmaModel.CompactMinimumTools

noncomputable section

private theorem partition_anchor_bound {X α E F : Type*}
    [Fintype X] [DecidableEq X] [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} (hm : 0 < m) (c : OrderedFinpartition m)
    (loc : X → α) (lab : Fin m → α) (anchor : α) (u : Fin m)
    (s : Fin c.length → X) (w : Fin c.length → X → E)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin c.length => X → E) F)
    {a B C : ℝ} (ha : 0 < a) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hM : ∀ i : Fin c.length, ∀ t : Fin c.length → X,
      ∀ z : Fin c.length → E,
        ‖M (fun b => Pi.single (t b) (z b))‖ ≤
          C * Real.exp (-a * dist anchor (loc (t i))) * ∏ b, ‖z b‖)
    (hw : ∀ b x j, ‖w b x‖ ≤ B * Real.exp (-a * dist (loc x) (lab (c.emb b j)))) :
    ‖M (fun b => Pi.single (s b) (w b (s b)))‖ ≤
      C * B ^ m * Real.exp (-(a / (4 * m)) * dist anchor (lab u)) *
        ∏ b, Real.exp (-(a / (4 * m)) *
          dist (loc (s b)) (lab (c.emb b ⟨0, c.partSize_pos b⟩))) := by
  let d (b : Fin c.length) (j : Fin (c.partSize b)) :=
    dist (loc (s b)) (lab (c.emb b j))
  let total := ∑ b, ∑ j, d b j
  let reps := ∑ b, d b ⟨0, c.partSize_pos b⟩
  let bu := (c.equivSigma.symm u).1
  have h0 (b : Fin c.length) : 0 ≤ ∑ j, d b j :=
    Finset.sum_nonneg fun _ _ => dist_nonneg
  have htotal : 0 ≤ total := Finset.sum_nonneg fun b _ => h0 b
  have hreps : reps ≤ total := by
    apply Finset.sum_le_sum
    intro b _
    exact Finset.single_le_sum (f := d b) (fun _ _ => dist_nonneg) (Finset.mem_univ _)
  have hslot (j : Fin m) :
      dist (loc (s (c.equivSigma.symm j).1)) (lab j) ≤ total := by
    let k := c.equivSigma.symm j
    have he : c.emb k.1 k.2 = j := c.equivSigma.apply_symm_apply j
    calc
      _ = d k.1 k.2 := by simp only [d, he]; rfl
      _ ≤ ∑ i, d k.1 i :=
        Finset.single_le_sum (f := d k.1) (fun _ _ => dist_nonneg) (Finset.mem_univ _)
      _ ≤ total := Finset.single_le_sum (fun b _ => h0 b) (Finset.mem_univ _)
  have htri : dist anchor (lab u) ≤ dist anchor (loc (s bu)) + 2 * total := by
    have h₁ := dist_triangle anchor (loc (s bu)) (lab u)
    have hu := hslot u
    change dist (loc (s bu)) (lab u) ≤ total at hu
    linarith
  have hprod : (∏ b, ‖w b (s b)‖) ≤ B ^ m * Real.exp (-(a / m) * total) := by
    calc
      _ ≤ ∏ b, B * Real.exp (-(a / m) * ∑ j, d b j) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro b _
        exact exponential_average_weaken (c.partSize_pos b) (c.partSize_le b) ha.le
          (by linarith) _ _ (hw b (s b))
      _ = B ^ c.length * Real.exp (-(a / m) * total) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, total,
          Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB c.length_le)
        (Real.exp_nonneg _)
  apply (hM bu s (fun b => w b (s b))).trans
  apply (mul_le_mul_of_nonneg_left hprod (mul_nonneg hC (Real.exp_nonneg _))).trans
  rw [← Real.exp_sum]
  rw [← Finset.mul_sum]
  change _ ≤ C * B ^ m * Real.exp (-(a / (4 * m)) * dist anchor (lab u)) *
    Real.exp (-(a / (4 * m)) * reps)
  have hrate : 0 < a / (4 * (m : ℝ)) := by positivity
  have hr : a / (4 * (m : ℝ)) ≤ a := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_le_iff₀ (by positivity : 0 < 4 * (m : ℝ))]
    nlinarith
  have hh : a / (m : ℝ) = 4 * (a / (4 * (m : ℝ))) := by ring
  calc
    _ = C * B ^ m * Real.exp (-a * dist anchor (loc (s bu)) -
        (a / m) * total) := by rw [sub_eq_add_neg, Real.exp_add]; ring_nf
    _ ≤ C * B ^ m * Real.exp (-(a / (4 * m)) * dist anchor (lab u) +
        -(a / (4 * m)) * reps) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      rw [hh]
      have h₁ := mul_le_mul_of_nonneg_left htri hrate.le
      have h₂ := mul_le_mul_of_nonneg_left hreps hrate.le
      have h₃ := mul_le_mul_of_nonneg_right hr
        (dist_nonneg (x := anchor) (y := loc (s bu)))
      nlinarith
    _ = _ := by rw [Real.exp_add]; ring


/-- The sitewise chain rule with a uniform exponential mass bound. The input
directions may lie in any normed space, with arbitrary metric labels. -/
theorem composition_anchor_decay {X α E F G : Type*}
    [Fintype X] [DecidableEq X] [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} (hm : 0 < m) (loc : X → α) (lab : Fin m → α) (anchor : α)
    (p : G) (f : (X → E) → F) (g : G → X → E) (d : Fin m → G)
    (hf : ContDiffAt ℝ m f (g p)) (hg : ContDiffAt ℝ m g p)
    {a B C N : ℝ} (ha : 0 < a) (hB : 1 ≤ B) (hC : 0 ≤ C) (hN : 1 ≤ N)
    (hsum : ∀ y : α, ∑ x, Real.exp (-(a / (4 * m)) * dist (loc x) y) ≤ N)
    (houter : ∀ k : ℕ, 0 < k → k ≤ m → ∀ i : Fin k,
      ∀ s : Fin k → X, ∀ w : Fin k → E,
      ‖iteratedFDeriv ℝ k f (g p) (fun b => Pi.single (s b) (w b))‖ ≤
        C * Real.exp (-a * dist anchor (loc (s i))) * ∏ b, ‖w b‖)
    (hinner : ∀ k : ℕ, 0 < k → k ≤ m → ∀ I : Fin k → Fin m,
      ∀ x j, ‖iteratedFDeriv ℝ k g p (d ∘ I) x‖ ≤
        B * Real.exp (-a * dist (loc x) (lab (I j)))) :
    ∀ u : Fin m, ‖iteratedFDeriv ℝ m (f ∘ g) p d‖ ≤
      Fintype.card (OrderedFinpartition m) * C * B ^ m * N ^ m *
        Real.exp (-(a / (4 * m)) * dist anchor (lab u)) := by
  classical
  intro u
  rw [iteratedFDeriv_comp hf hg (le_refl (m : WithTop ℕ∞))]
  simp only [FormalMultilinearSeries.taylorComp, sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries]
  apply (norm_sum_le _ _).trans
  have h (c : OrderedFinpartition m) :
      ‖iteratedFDeriv ℝ c.length f (g p)
        (fun b => iteratedFDeriv ℝ (c.partSize b) g p (d ∘ c.emb b))‖ ≤
        C * B ^ m * N ^ m * Real.exp (-(a / (4 * m)) * dist anchor (lab u)) := by
    let w (b : Fin c.length) := iteratedFDeriv ℝ (c.partSize b) g p (d ∘ c.emb b)
    let M := iteratedFDeriv ℝ c.length f (g p)
    change ‖M w‖ ≤ _
    have hw (b : Fin c.length) : w b = ∑ x : X, Pi.single x (w b x) := by
      ext x
      simp [Pi.single_apply]
    conv_lhs =>
      rw [show w = fun b => ∑ x : X, Pi.single x (w b x) from funext hw]
      rw [ContinuousMultilinearMap.map_sum]
    apply (norm_sum_le _ _).trans
    let cst := C * B ^ m * Real.exp (-(a / (4 * m)) * dist anchor (lab u))
    let k (b : Fin c.length) (x : X) :=
      Real.exp (-(a / (4 * m)) * dist (loc x) (lab (c.emb b ⟨0, c.partSize_pos b⟩)))
    calc
      _ ≤ ∑ s : Fin c.length → X, cst * ∏ b, k b (s b) :=
        Finset.sum_le_sum fun s _ =>
          partition_anchor_bound hm c loc lab anchor u s w M ha hB hC
            (houter c.length (c.length_pos hm) c.length_le)
            (fun b x j => hinner (c.partSize b) (c.partSize_pos b)
              (c.partSize_le b) (c.emb b) x j)
      _ ≤ cst * N ^ m := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by dsimp [cst]; positivity)
        exact (finite_product_sum_bound k (fun _ _ => Real.exp_nonneg _) (fun b => hsum _)).trans
          (by rw [Fintype.card_fin]; exact pow_le_pow_right₀ hN c.length_le)
      _ = _ := by dsimp [cst]; ring
  calc
    _ ≤ ∑ _ : OrderedFinpartition m,
      C * B ^ m * N ^ m * Real.exp (-(a / (4 * m)) * dist anchor (lab u)) :=
      Finset.sum_le_sum fun c _ => h c
    _ = _ := by simp; ring



end

end SigmaModel.CompactMinimumTools
