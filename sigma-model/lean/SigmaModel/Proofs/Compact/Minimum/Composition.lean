module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Decaying mixed derivatives of compositions (P2:L1053)

The ordered-partition chain rule preserves exponential decay in every pair of
input labels, with a constant controlled by exponential row sums.
-/

public section

open scoped ENat

namespace SigmaModel.CompactMinimumTools

noncomputable section

theorem average_exponential_bound {k : ℕ} (hk : 0 < k) {a B t : ℝ} (ha : 0 ≤ a)
    (hB : 0 ≤ B) (d : Fin k → ℝ)
    (h : ∀ i, t ≤ B * Real.exp (-a * d i)) :
    t ≤ B * Real.exp (-(a / k) * ∑ i, d i) := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k)) d
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
  have hd : ∑ j, d j ≤ k * d i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j hj => hi j hj
  apply (h i).trans
  apply mul_le_mul_of_nonneg_left _ hB
  apply Real.exp_le_exp.mpr
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hdiv : (∑ j, d j) / k ≤ d i := (div_le_iff₀ hk').2 (by simpa [mul_comm] using hd)
  calc
    -a * d i ≤ -a * ((∑ j, d j) / k) :=
      mul_le_mul_of_nonpos_left hdiv (neg_nonpos.mpr ha)
    _ = -(a / k) * ∑ j, d j := by ring

theorem finite_product_sum_bound {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (f : J → X → ℝ) {N : ℝ} (hf : ∀ i x, 0 ≤ f i x) (hs : ∀ i, ∑ x, f i x ≤ N) :
    ∑ t : J → X, ∏ i, f i (t i) ≤ N ^ Fintype.card J := by
  classical
  have he : (∑ t : J → X, ∏ i, f i (t i)) = ∏ i, ∑ x, f i x := by
    simpa using (Finset.sum_prod_piFinset (Finset.univ : Finset X) f)
  rw [he]
  calc
    _ ≤ ∏ _ : J, N := Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun x _ => hf i x)
      (fun i _ => hs i)
    _ = _ := by simp

theorem exponential_average_weaken {α : Type*} [PseudoMetricSpace α] {m k : ℕ}
    (hk : 0 < k) (hkm : k ≤ m) {a B t : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (x : α) (y : Fin k → α) (h : ∀ i, t ≤ B * Real.exp (-a * dist x (y i))) :
    t ≤ B * Real.exp (-(a / m) * ∑ i, dist x (y i)) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hk hkm)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  apply (average_exponential_bound hk ha hB _ h).trans
  apply mul_le_mul_of_nonneg_left _ hB
  apply Real.exp_le_exp.mpr
  have hd : 0 ≤ ∑ i, dist x (y i) := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hr : a / (m : ℝ) ≤ a / (k : ℝ) :=
    div_le_div_of_nonneg_left ha hk' (by exact_mod_cast hkm)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hr) hd

private theorem partition_term_bound {X α E F : Type*}
    [Fintype X] [DecidableEq X] [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} (hm : 0 < m) (c : OrderedFinpartition m)
    (loc : X → α) (lab : Fin m → α) (u v : Fin m)
    (s : Fin c.length → X) (w : Fin c.length → X → E)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin c.length => X → E) F)
    {a B C : ℝ} (ha : 0 < a) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hM : ∀ i j : Fin c.length, ∀ t : Fin c.length → X,
      ∀ z : Fin c.length → E,
        ‖M (fun b => Pi.single (t b) (z b))‖ ≤
          C * Real.exp (-a * dist (loc (t i)) (loc (t j))) * ∏ b, ‖z b‖)
    (hw : ∀ b x j, ‖w b x‖ ≤ B * Real.exp (-a * dist (loc x) (lab (c.emb b j)))) :
    ‖M (fun b => Pi.single (s b) (w b (s b)))‖ ≤
      C * B ^ m * Real.exp (-(a / (4 * m)) * dist (lab u) (lab v)) *
        ∏ b, Real.exp (-(a / (4 * m)) *
          dist (loc (s b)) (lab (c.emb b ⟨0, c.partSize_pos b⟩))) := by
  let d (b : Fin c.length) (j : Fin (c.partSize b)) :=
    dist (loc (s b)) (lab (c.emb b j))
  let total := ∑ b, ∑ j, d b j
  let reps := ∑ b, d b ⟨0, c.partSize_pos b⟩
  let bu := (c.equivSigma.symm u).1
  let bv := (c.equivSigma.symm v).1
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
  have htri : dist (lab u) (lab v) ≤ dist (loc (s bu)) (loc (s bv)) + 2 * total := by
    have h₁ := dist_triangle (lab u) (loc (s bu)) (lab v)
    have h₂ := dist_triangle (loc (s bu)) (loc (s bv)) (lab v)
    rw [dist_comm (lab u) (loc (s bu))] at h₁
    have hu := hslot u
    have hv := hslot v
    change dist (loc (s bu)) (lab u) ≤ total at hu
    change dist (loc (s bv)) (lab v) ≤ total at hv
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
  apply (hM bu bv s (fun b => w b (s b))).trans
  apply (mul_le_mul_of_nonneg_left hprod (mul_nonneg hC (Real.exp_nonneg _))).trans
  rw [← Real.exp_sum]
  rw [← Finset.mul_sum]
  change _ ≤ C * B ^ m * Real.exp (-(a / (4 * m)) * dist (lab u) (lab v)) *
    Real.exp (-(a / (4 * m)) * reps)
  have hrate : 0 < a / (4 * (m : ℝ)) := by positivity
  have hr : a / (4 * (m : ℝ)) ≤ a := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_le_iff₀ (by positivity : 0 < 4 * (m : ℝ))]
    nlinarith
  have hh : a / (m : ℝ) = 4 * (a / (4 * (m : ℝ))) := by ring
  calc
    _ = C * B ^ m * Real.exp (-a * dist (loc (s bu)) (loc (s bv)) -
        (a / m) * total) := by rw [sub_eq_add_neg, Real.exp_add]; ring_nf
    _ ≤ C * B ^ m * Real.exp (-(a / (4 * m)) * dist (lab u) (lab v) +
        -(a / (4 * m)) * reps) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      rw [hh]
      have h₁ := mul_le_mul_of_nonneg_left htri hrate.le
      have h₂ := mul_le_mul_of_nonneg_left hreps hrate.le
      have h₃ := mul_le_mul_of_nonneg_right hr
        (dist_nonneg (x := loc (s bu)) (y := loc (s bv)))
      nlinarith
    _ = _ := by rw [Real.exp_add]; ring


/-- The sitewise chain rule with a uniform exponential mass bound. The input
directions may lie in any normed space, with arbitrary metric labels. -/
theorem composition_decay {X α E F G : Type*}
    [Fintype X] [DecidableEq X] [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} (hm : 0 < m) (loc : X → α) (lab : Fin m → α)
    (p : G) (f : (X → E) → F) (g : G → X → E) (d : Fin m → G)
    (hf : ContDiffAt ℝ m f (g p)) (hg : ContDiffAt ℝ m g p)
    {a B C N : ℝ} (ha : 0 < a) (hB : 1 ≤ B) (hC : 0 ≤ C) (hN : 1 ≤ N)
    (hsum : ∀ y : α, ∑ x, Real.exp (-(a / (4 * m)) * dist (loc x) y) ≤ N)
    (houter : ∀ k : ℕ, 0 < k → k ≤ m → ∀ i j : Fin k,
      ∀ s : Fin k → X, ∀ w : Fin k → E,
      ‖iteratedFDeriv ℝ k f (g p) (fun b => Pi.single (s b) (w b))‖ ≤
        C * Real.exp (-a * dist (loc (s i)) (loc (s j))) * ∏ b, ‖w b‖)
    (hinner : ∀ k : ℕ, 0 < k → k ≤ m → ∀ I : Fin k → Fin m,
      ∀ x j, ‖iteratedFDeriv ℝ k g p (d ∘ I) x‖ ≤
        B * Real.exp (-a * dist (loc x) (lab (I j)))) :
    ∀ u v : Fin m, ‖iteratedFDeriv ℝ m (f ∘ g) p d‖ ≤
      Fintype.card (OrderedFinpartition m) * C * B ^ m * N ^ m *
        Real.exp (-(a / (4 * m)) * dist (lab u) (lab v)) := by
  classical
  intro u v
  rw [iteratedFDeriv_comp hf hg (le_refl (m : WithTop ℕ∞))]
  simp only [FormalMultilinearSeries.taylorComp, sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries]
  apply (norm_sum_le _ _).trans
  have h (c : OrderedFinpartition m) :
      ‖iteratedFDeriv ℝ c.length f (g p)
        (fun b => iteratedFDeriv ℝ (c.partSize b) g p (d ∘ c.emb b))‖ ≤
        C * B ^ m * N ^ m * Real.exp (-(a / (4 * m)) * dist (lab u) (lab v)) := by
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
    let cst := C * B ^ m * Real.exp (-(a / (4 * m)) * dist (lab u) (lab v))
    let k (b : Fin c.length) (x : X) :=
      Real.exp (-(a / (4 * m)) * dist (loc x) (lab (c.emb b ⟨0, c.partSize_pos b⟩)))
    calc
      _ ≤ ∑ s : Fin c.length → X, cst * ∏ b, k b (s b) :=
        Finset.sum_le_sum fun s _ =>
          partition_term_bound hm c loc lab u v s w M ha hB hC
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
      C * B ^ m * N ^ m * Real.exp (-(a / (4 * m)) * dist (lab u) (lab v)) :=
      Finset.sum_le_sum fun c _ => h c
    _ = _ := by simp; ring


/-- Composition into a fixed-dimensional readout preserves decay to each input
label. The dimension of the domain of the inner map does not enter the bound. -/
theorem anchored_composition_decay {α E F G : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} (hm : 0 < m) (x : α) (lab : Fin m → α)
    (p : G) (f : E → F) (g : G → E) (d : Fin m → G)
    (hf : ContDiffAt ℝ m f (g p)) (hg : ContDiffAt ℝ m g p)
    {a B C : ℝ} (ha : 0 ≤ a) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (houter : ∀ k : ℕ, 0 < k → k ≤ m → ‖iteratedFDeriv ℝ k f (g p)‖ ≤ C)
    (hinner : ∀ k : ℕ, 0 < k → k ≤ m → ∀ I : Fin k → Fin m,
      ∀ j, ‖iteratedFDeriv ℝ k g p (d ∘ I)‖ ≤ B * Real.exp (-a * dist x (lab (I j)))) :
    ∀ u : Fin m, ‖iteratedFDeriv ℝ m (f ∘ g) p d‖ ≤
      Fintype.card (OrderedFinpartition m) * C * B ^ m * Real.exp (-a * dist x (lab u)) := by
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
        C * B ^ m * Real.exp (-a * dist x (lab u)) := by
    let k := c.equivSigma.symm u
    let w (b : Fin c.length) := iteratedFDeriv ℝ (c.partSize b) g p (d ∘ c.emb b)
    have hslot : c.emb k.1 k.2 = u := c.equivSigma.apply_symm_apply u
    have hu := hinner (c.partSize k.1) (c.partSize_pos k.1)
      (c.partSize_le k.1) (c.emb k.1) k.2
    have hu' : ‖w k.1‖ ≤ B * Real.exp (-a * dist x (lab u)) := by
      simpa [w, Function.comp_def, hslot] using hu
    have hw (b : Fin c.length) : ‖w b‖ ≤ B := by
      apply (hinner (c.partSize b) (c.partSize_pos b) (c.partSize_le b)
        (c.emb b) ⟨0, c.partSize_pos b⟩).trans
      apply mul_le_of_le_one_right (by linarith)
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) dist_nonneg)
    have hprod : ∏ b, ‖w b‖ ≤ B ^ m * Real.exp (-a * dist x (lab u)) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k.1)]
      calc
        _ ≤ (∏ _b ∈ Finset.univ.erase k.1, B) *
            (B * Real.exp (-a * dist x (lab u))) := by
          exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun b _ => hw b)) hu' (norm_nonneg _) (by positivity)
        _ = B ^ c.length * Real.exp (-a * dist x (lab u)) := by
          rw [← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ k.1)]
          simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB c.length_le)
          (Real.exp_nonneg _)
    exact ((iteratedFDeriv ℝ c.length f (g p)).le_opNorm w).trans
      ((mul_le_mul (houter c.length (c.length_pos hm) c.length_le) hprod
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC).trans_eq (by ring))
  calc
    _ ≤ ∑ _ : OrderedFinpartition m, C * B ^ m * Real.exp (-a * dist x (lab u)) :=
      Finset.sum_le_sum fun c _ => h c
    _ = _ := by simp; ring


/-- Extend a bound on unit site directions to arbitrary site directions by
multilinearity. -/
theorem site_multilinear_bound {X E F : Type*} [Fintype X] [DecidableEq X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => X → E) F)
    (s : Fin m → X) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v : Fin m → E, (∀ i, ‖v i‖ ≤ 1) →
      ‖M (fun i => Pi.single (s i) (v i))‖ ≤ B) (w : Fin m → E) :
    ‖M (fun i => Pi.single (s i) (w i))‖ ≤ B * ∏ i, ‖w i‖ := by
  classical
  by_cases hw : ∃ i, w i = 0
  · obtain ⟨i, hi⟩ := hw
    have hzero : (fun j => @Pi.single X (fun _ => E) _ _ (s j) (w j)) i = 0 := by simp [hi]
    rw [M.map_coord_zero i hzero, norm_zero]
    positivity
  · have hw' : ∀ i, w i ≠ 0 := fun i hi => hw ⟨i, hi⟩
    let v (i : Fin m) := ‖w i‖⁻¹ • w i
    have hv (i : Fin m) : ‖v i‖ ≤ 1 := by
      simp only [v, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw' i)), le_refl]
    have he (i : Fin m) : (Pi.single (s i) (w i) : X → E) =
        ‖w i‖ • Pi.single (s i) (v i) := by
      rw [← Pi.single_smul]
      dsimp only [v]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hw' i)), one_smul]
    simp_rw [he, M.map_smul_univ, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)]
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (h v hv) (Finset.prod_nonneg fun _ _ => norm_nonneg _)


end

end SigmaModel.CompactMinimumTools
