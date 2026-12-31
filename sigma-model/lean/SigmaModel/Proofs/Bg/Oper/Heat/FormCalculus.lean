module

public import SigmaModel.Statements.Bg.Oper.Spectrum

/-!
# Weak form and bounded multiplier identities

Shared by the heat-calculus proofs, using the graph form of L217–L226.
-/

public section

open Filter RCLike
open scoped InnerProductSpace NNReal Topology

namespace SigmaModel.Bg.HeatCalculus

open Spectrum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {G : Submodule ℂ (WithLp 2 (E × F))} {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

theorem realSymbol {m : ℝ≥0 → ℝ} (hm : Measurable m) (C : ℝ) (hC : ∀ r, |m r| ≤ C) :
    IsSymbol (fun r => (m r : ℂ)) :=
  ⟨Complex.continuous_ofReal.measurable.comp hm, C, fun r => by simpa using hC r⟩

theorem symbolMul {m n : ℝ≥0 → ℂ} (hm : IsSymbol m) (hn : IsSymbol n) :
    IsSymbol (fun r => m r * n r) := by
  obtain ⟨hm, A, hA⟩ := hm
  obtain ⟨hn, B, hB⟩ := hn
  exact ⟨hm.mul hn, A * B, fun r => by
    rw [norm_mul]
    exact mul_le_mul (hA r) (hB r) (norm_nonneg _) ((norm_nonneg _).trans (hA r))⟩

theorem symbolConst (c : ℂ) : IsSymbol (fun _ => c) :=
  ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

theorem symbolSub {m n : ℝ≥0 → ℂ} (hm : IsSymbol m) (hn : IsSymbol n) :
    IsSymbol (fun r => m r - n r) := by
  obtain ⟨hm, A, hA⟩ := hm
  obtain ⟨hn, B, hB⟩ := hn
  exact ⟨hm.sub hn, A + B, fun r => (norm_sub_le _ _).trans (add_le_add (hA r) (hB r))⟩

theorem calculusSub (hP : IsCalculus P) {m n : ℝ≥0 → ℂ} (hm : IsSymbol m)
    (hn : IsSymbol n) : P (fun r => m r - n r) = P m - P n := by
  have hneg : IsSymbol (fun r => (-1 : ℂ) * n r) := symbolMul (symbolConst _) hn
  rw [show (fun r => m r - n r) = (fun r => m r + (-1 : ℂ) * n r) by
    funext r; simp [sub_eq_add_neg], hP.add m _ hm hneg, hP.smul _ n hn]
  simp [sub_eq_add_neg]

theorem calculusRealOrder (hP : IsCalculus P) {m n : ℝ≥0 → ℝ}
    (hm : IsSymbol (fun r => (m r : ℂ))) (hn : IsSymbol (fun r => (n r : ℂ)))
    (hle : ∀ r, m r ≤ n r) (f : E) :
    re ⟪f, P (fun r => (m r : ℂ)) f⟫_ℂ ≤ re ⟪f, P (fun r => (n r : ℂ)) f⟫_ℂ := by
  have hpos := hP.positive _ (symbolSub hn hm) (fun r => by simpa using hle r)
  rw [calculusSub hP hn hm] at hpos
  have h := hpos.re_inner_nonneg_right f
  simpa [inner_sub_right, sub_nonneg] using h

theorem realSymbolAdjoint (hP : IsCalculus P) {m : ℝ≥0 → ℝ}
    (hm : IsSymbol (fun r => (m r : ℂ))) :
    (P (fun r => (m r : ℂ))).adjoint = P (fun r => (m r : ℂ)) := by
  simpa [Complex.star_def] using (hP.star _ hm).symm

theorem strong_tendsto {T : Type*} {l : Filter T} [l.IsCountablyGenerated]
    (hP : IsCalculus P) {m : T → ℝ≥0 → ℂ} {a : ℝ≥0 → ℂ}
    (ha : IsSymbol a) {C : ℝ}
    (hm : ∀ᶠ t in l, IsSymbol (m t) ∧ ∀ r, ‖m t r‖ ≤ C)
    (hlim : ∀ r, Tendsto (fun t => m t r) l (𝓝 (a r))) (f : E) :
    Tendsto (fun t => P (m t) f) l (𝓝 (P a f)) := by
  classical
  obtain ⟨A, hA⟩ := ha.2
  rw [tendsto_iff_seq_tendsto]
  intro x hx
  let b (j : ℕ) := if IsSymbol (m (x j)) ∧ ∀ r, ‖m (x j) r‖ ≤ C then m (x j) else a
  have hb : ∀ᶠ j in atTop, b j = m (x j) :=
    (hx.eventually hm).mono fun j hj => ite_eq_left hj
  have hbs (j : ℕ) : IsSymbol (b j) := by
    unfold b
    split
    next hj => exact hj.1
    next => exact ha
  have hbC (j : ℕ) (r : ℝ≥0) : ‖b j r‖ ≤ max C A := by
    unfold b
    split
    next hj => exact (hj.2 r).trans (le_max_left _ _)
    next => exact (hA r).trans (le_max_right _ _)
  have hba (r : ℝ≥0) : Tendsto (fun j => b j r) atTop (𝓝 (a r)) :=
    ((hlim r).comp hx).congr' (hb.mono fun j hj => congrFun hj.symm r)
  exact (hP.strong_limit b a _ hbs ha hbC hba f).congr'
    (hb.mono fun j hj => by simp [hj])

theorem resolvent_bound {s : ℝ} (hs : 0 ≤ s) (r : ℝ≥0) :
    ‖resolventSymbol s r‖ ≤ 1 := by
  have hr : 0 ≤ (r : ℝ) := r.2
  have h : 1 ≤ 1 + s * (r : ℝ) := by linarith [mul_nonneg hs hr]
  have heq : resolventSymbol s r = (((1 + s * (r : ℝ))⁻¹ : ℝ) : ℂ) := by
    push_cast [resolventSymbol]
    rfl
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ h

theorem resolvent_isSymbol {s : ℝ} (hs : 0 ≤ s) : IsSymbol (resolventSymbol s) :=
  ⟨by unfold resolventSymbol; fun_prop, 1, resolvent_bound hs⟩

private theorem resolvent_solution (hP : IsFormCalculus G P) {s : ℝ} (hs : 0 < s) (f : E) :
    ∃ d : F, SolvesGraphForm G s f (WithLp.toLp 2 (P (resolventSymbol s) f, d)) := by
  obtain ⟨u, ⟨hu, heq⟩, _⟩ := hP.resolvent s hs f
  refine ⟨u.snd, ?_⟩
  have hp : WithLp.toLp 2 (P (resolventSymbol s) f, u.snd) = u := by
    rw [← heq]
    exact WithLp.toLp_ofLp 2 u
  rwa [hp]

omit [CompleteSpace E] in
private theorem re_form_energy (s : ℝ) (x : E) (d : F) :
    (⟪x, x⟫_ℂ + (s : ℂ) * ⟪d, d⟫_ℂ).re = ‖x‖ ^ 2 + s * ‖d‖ ^ 2 := by
  simp [inner_self_eq_norm_sq_to_K, pow_two, Complex.mul_re, Complex.mul_im]

omit [CompleteSpace E] in
private theorem form_solution_unique {s : ℝ} (hs : 0 < s) {f : E}
    {u v : WithLp 2 (E × F)} (hu : SolvesGraphForm G s f u) (hv : SolvesGraphForm G s f v) :
    u = v := by
  let w := u - v
  have hw : w ∈ G := G.sub_mem hu.1 hv.1
  have heq : ⟪w.fst, w.fst⟫_ℂ + (s : ℂ) * ⟪w.snd, w.snd⟫_ℂ = 0 := by
    change ⟪u.fst - v.fst, w.fst⟫_ℂ + (s : ℂ) * ⟪u.snd - v.snd, w.snd⟫_ℂ = 0
    rw [inner_sub_left, inner_sub_left]
    linear_combination hu.2 w hw - hv.2 w hw
  have hn := congrArg Complex.re heq
  rw [re_form_energy, Complex.zero_re] at hn
  have hf : ‖w.fst‖ ^ 2 = 0 := by nlinarith [mul_nonneg hs.le (sq_nonneg ‖w.snd‖)]
  have hd : ‖w.snd‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : s * ‖w.snd‖ ^ 2 = 0)).resolve_left hs.ne'
  have hz : ‖w‖ ^ 2 = 0 := by rw [WithLp.prod_norm_sq_eq_of_L2, hf, hd, add_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa using hz))

theorem generator_resolvent (hP : IsFormCalculus G P) {f h : E} (hf : IsGenerator G f h) :
    P (resolventSymbol 1) (f + h) = f := by
  obtain ⟨d, hd, hadj⟩ := hf
  obtain ⟨e, he⟩ := resolvent_solution hP one_pos (f + h)
  have hsol : SolvesGraphForm G 1 (f + h) (WithLp.toLp 2 (f, d)) :=
    ⟨hd, fun v hv => by simp [inner_add_left, hadj v hv]⟩
  exact congrArg WithLp.fst (form_solution_unique one_pos he hsol)

theorem resolvent_generator (hP : IsFormCalculus G P) (a : E) :
    ∃ d : F, WithLp.toLp 2 (P (resolventSymbol 1) a, d) ∈ G ∧
      GraphAdjoint G d (a - P (resolventSymbol 1) a) := by
  obtain ⟨d, hd, hweak⟩ := resolvent_solution hP one_pos a
  refine ⟨d, hd, fun v hv => ?_⟩
  simp only [inner_sub_left]
  have h := hweak v hv
  change ⟪P (resolventSymbol 1) a, v.fst⟫_ℂ + (↑(1 : ℝ) : ℂ) *
    ⟪d, v.snd⟫_ℂ = ⟪a, v.fst⟫_ℂ at h
  simp only [Complex.ofReal_one, one_mul] at h
  exact sub_eq_of_eq_add (by rw [add_comm]; exact h.symm)

end SigmaModel.Bg.HeatCalculus
