module

public import SigmaModel.Proofs.Cost.PathMoments.Power

/-!
# One-step spatial power estimate for CostPathMoments (L5062–L5070)
-/

public section

open MeasureTheory
open scoped ENNReal Matrix
open Classical

namespace SigmaModel.CostPathMoments

open CostPathLength CostPathLength.HistoryPath FormCalc

variable {n J : ℕ} {X : TorusChain} (D : HistoryPath X n J)

/-- The spatial average of the p-th powers of the renormalized retained matrices. -/
@[expose] noncomputable def powerMean (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) (i : ℕ)
    (ω : X.LocHistory J n) : ℝ :=
  (D.Q.card : ℝ)⁻¹ * ∑ x ∈ D.Q, D.size A i x ω ^ p

theorem size_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (i : ℕ)
    (x : X.Grp 0) (ω : X.LocHistory J n) : 0 ≤ D.size A i x ω := by
  unfold HistoryPath.size
  split <;> positivity

theorem size_bound (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (hN : soNormSq A ≤ 1) {i : ℕ} (hi : i < D.levels.length)
    (hBm : 1 ≤ D.B D.m) (x : X.Grp 0) (ω : X.LocHistory J n) :
    D.size A i x ω ≤ Real.sqrt (D.B (D.k i)) := by
  unfold HistoryPath.size
  split
  · have hr : soNormSq (D.R A i x ω) ≤ 1 := (retain_norm_le _ _ hA _).trans hN
    have h₁ : Real.sqrt (soNormSq (D.R A i x ω)) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hr
    have hb := D.stiffness_pos _ (D.k_le hi)
    calc
      _ ≤ Real.sqrt (D.B (D.k i) / D.B D.m) * 1 :=
        mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact Real.sqrt_le_sqrt (div_le_self hb.le hBm)
  · positivity

theorem powerMean_supported (A : Matrix (Fin n) (Fin n) ℝ) {p : ℝ} (hp : 0 < p)
    (i : ℕ) (ω : X.LocHistory J n) :
    powerMean D A p i ω = (D.Q.card : ℝ)⁻¹ * ∑ x ∈ D.S,
      (Real.sqrt (D.B (D.k i) / D.B D.m) * Real.sqrt (soNormSq (D.R A i x ω))) ^ p := by
  unfold powerMean HistoryPath.size
  congr 1
  simp_rw [ite_pow, Real.zero_rpow hp.ne']
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨D.subset_Q h, h⟩⟩

theorem sqrt_scale {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Real.sqrt (c / d) = Real.sqrt (b / d) / Real.sqrt (b / c) := by
  rw [← Real.sqrt_div (div_nonneg hb.le hd.le)]
  congr 1
  field_simp

/-- Average over the child cells of each parent, then apply the angular speed
bound to that parent's incoming matrix. -/
theorem power_step (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hspeed : ∀ (ι : Type) [Fintype ι] [Nonempty ι],
      ∀ (e : Sph n) (v : ι → Sph n) (α : ℝ), 1 / 2 ≤ α → α ≤ 1 →
      ∀ M : Matrix (Fin n) (Fin n) ℝ, M.transpose = -M → horizontalPart e M = M →
      (Fintype.card ι : ℝ)⁻¹ *
        (∑ x, (Real.sqrt (soNormSq (horizontalPart (v x) M)) / Real.sqrt α) ^ p)
        ≤ (Real.sqrt (soNormSq M)) ^ p * (1 + C * directionError e v α))
    {i l h : ℕ} (hi : i + 1 < D.levels.length) (hl : l = D.k (i + 1))
    (hk : l + h = D.k i) (hJ : l + h ≤ J)
    (ha : 1 / 2 ≤ D.B (l + h) / D.B l) (ha' : D.B (l + h) / D.B l ≤ 1)
    (ω : X.LocHistory J n) :
    powerMean D A p (i + 1) ω ≤ (D.Q.card : ℝ)⁻¹ * ∑ x ∈ D.Q,
      D.size A i x ω ^ p * (1 + C * D.cellError l h hJ x ω) := by
  have hi' : i < D.levels.length := by omega
  have hb := D.stiffness_pos _ (D.k_le hi')
  have hc := D.stiffness_pos _ (D.k_le hi)
  have hd := D.stiffness_pos _ le_rfl
  let α := D.B (l + h) / D.B l
  let F : X.Grp l → ℝ := fun y =>
    let M := D.coarseR A hi' (cast (congrArg X.Grp hk) (X.liftAncestor D.g l h y)) ω
    (Real.sqrt (D.B l / D.B D.m) *
      Real.sqrt (soNormSq (horizontalPart (ω ⟨l, by omega⟩ y) M))) ^ p
  have hcast (a b : ℕ) (hab : a = b) (x : X.Grp 0) :
      cast (congrArg X.Grp hab) (ancestorAt X D.g a x) = ancestorAt X D.g b x := by
    subst b
    rfl
  have hf (x : X.Grp 0) : F (ancestorAt X D.g l x) =
      (Real.sqrt (D.B (D.k (i + 1)) / D.B D.m) *
        Real.sqrt (soNormSq (D.R A (i + 1) x ω))) ^ p := by
    unfold F
    have he : cast (congrArg X.Grp hk) (X.liftAncestor D.g l h (ancestorAt X D.g l x)) =
        ancestorAt X D.g (D.k i) x := by
      rw [← ancestorAt_add D.Lpos D.compatible l h hJ]
      exact hcast _ _ hk x
    rw [he, D.coarseR_read A hi', ← ancestorSpin_eq ω (by omega), ← show
      D.spin ω x l = costAncestorSpin D.g ω l x from rfl, D.R_succ A hi]
    rw [hl]
  rw [powerMean_supported D A hp]
  simp_rw [← hf]
  rw [microscopic_parent_average D.Lpos D.compatible l h hJ D.S
    (fun x y he hx => D.saturated _ (hk ▸ D.k_le hi') x y he hx) F]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.sum_le_sum (g := fun x => D.size A i x ω ^ p *
    (1 + C * D.cellError l h hJ x ω)) ?_).trans ?_
  · intro x hx
    let T := D.children l h x
    have hcard : (T.card : ℝ) = (D.L : ℝ) ^ (2 * h) :=
      fibre_card D.Lpos D.compatible l h hJ _
    have hne : T.Nonempty := fibre_nonempty D.Lpos D.compatible l h hJ _
    let _ : Nonempty T := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    have he (y : T) : F y.val =
        (Real.sqrt (D.B (l + h) / D.B D.m) *
          (Real.sqrt (soNormSq (horizontalPart (ω ⟨l, by omega⟩ y.val) (D.R A i x ω))) /
            Real.sqrt α)) ^ p := by
      dsimp [F]
      rw [(Finset.mem_filter.mp y.property).2, hcast _ _ hk x, D.coarseR_read A hi']
      rw [sqrt_scale (hk ▸ hb) (hl.symm ▸ hc) hd]
      dsimp [α]
      rw [div_mul_eq_mul_div, mul_div_assoc]
    have hC' := hspeed T (D.spin ω x (l + h)) (fun y => ω ⟨l, by omega⟩ y.val)
      α ha ha' (D.R A i x ω) (D.R_skew A hA i x ω)
      (by rw [hk]; exact D.R_horizontal A hA hi' x ω)
    have hcard' : (D.L : ℝ) ^ (2 * h) = (Fintype.card T : ℝ) := by
      simpa [Fintype.card_coe] using hcard.symm
    change ((D.L : ℝ) ^ (2 * h))⁻¹ * ∑ y ∈ T, F y ≤ _
    rw [← Finset.sum_coe_sort T F, Finset.sum_congr rfl (fun y _ => he y), hcard']
    simp only [Real.mul_rpow (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)), ← Finset.mul_sum]
    rw [← mul_assoc, mul_comm (Fintype.card T : ℝ)⁻¹, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hC' (Real.rpow_nonneg (Real.sqrt_nonneg _) _)).trans_eq ?_
    rw [← mul_assoc, ← Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      HistoryPath.size, HistoryPath.cellError]
    simp only [hx, ite_true, ← hk]
    rfl
  · exact Finset.sum_le_sum_of_subset_of_nonneg D.subset_Q fun x _ _ =>
      mul_nonneg (Real.rpow_nonneg (size_nonneg D A i x ω) _)
        (by positivity [D.cellError_nonneg l h hJ x ω])

end SigmaModel.CostPathMoments
