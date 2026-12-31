module

public import YMFlow.M2.Proofs.GraphsBound.Dep
public import YMFlow.M2.Proofs.GraphsBound.Diff
public import YMFlow.M2.Proofs.GraphsBound.Out
public import YMFlow.M2.Proofs.GraphsBound.Inputs
public import YMFlow.Lib.Graphs.PJ1
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Series.Series06

/-!
# l.graphs (i), (ii): the graph sums converge, are bounded, and are Lipschitz in `K` and the forms

Part (i): `PartDep` (helper `Dep`). Part (ii) (`PartBounds`): with `c₁, C₁` of
l.fluctuation at `(η, ν)`, the rate `ν' = r = min ν (c₁/2)`; `|Γ| ≤ C₁`, `m_r(Γ) ≤ m = 4 C₁ S(c₁ - r)`,
`m_r(slotS J) ≤ 1 + m`, the seeds `‖Y_{j,d}‖_r ≤ M₀` (x.vertices `PartNorm`); the kernels `‖U_{j,k,d}‖_r ≤ B_k`
(`norm_heatU`), the differences `‖U - U'‖_r ≤ e_k t` (`diff_heatU`, with l.fluctuation (v) for `Γ - Γ'`, `J - J'`),
the outputs by the substitution estimates (`heatOut_le`, `heatOut_dsub`) and `‖toForm F‖_r ≤ ‖F‖_{r, b y}`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GraphsBound

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ}

theorem CaB_nonneg {n : ℕ} {c₁ C₁ r M₀ : ℝ} (hC : 0 ≤ C₁) (hM : 0 ≤ M₀) : 0 ≤ Lib.Graphs.CaB n c₁ C₁ r M₀ := by
  have := Lib.Graphs.mcB_nonneg (c₁ := c₁) (r := r) hC
  have := Lib.Graphs.BkB_nonneg (n := n) (c₁ := c₁) (r := r) hC hM (2 * n)
  unfold Lib.Graphs.CaB; positivity

theorem out_le2 {n l : ℕ} (hl : l ≤ n + 2) {mS m B e : ℝ} (hmS : 1 ≤ mS) (hm : 0 ≤ m) (hB : 0 ≤ B) (he : 0 ≤ e) :
    (l.factorial : ℝ) * ((((2 * n : ℕ) : ℝ) + 1) * (mS ^ l * e + l * (m * (2 * mS) ^ (l - 1)) * B)) ≤
      ((n + 2).factorial : ℝ) * ((((2 * n : ℕ) : ℝ) + 1) *
        (mS ^ (n + 2) * e + ((n : ℝ) + 2) * (m * (2 * mS) ^ (n + 2)) * B)) := by
  have h1 : (l.factorial : ℝ) ≤ (n + 2).factorial := by exact_mod_cast Nat.factorial_le hl
  have h2 : mS ^ l ≤ mS ^ (n + 2) := pow_le_pow_right₀ hmS hl
  have h3 : (2 * mS) ^ (l - 1) ≤ (2 * mS) ^ (n + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have h4 : (l : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hl
  have h5 : 0 ≤ (2 * mS) ^ (l - 1) := by positivity
  have h6 : 0 ≤ mS ^ l := by positivity
  gcongr

theorem real_of_wnorm {Kd : Kern} {ν x E t : ℝ} {δ : ℝ≥0∞} (hE : 0 ≤ E) (ht : 0 ≤ t) (hδK : Kd.wnorm ν ≤ δ)
    (hδt : δ = ENNReal.ofReal t) (h : ENNReal.ofReal |x| ≤ ENNReal.ofReal E * Kd.wnorm ν) : |x| ≤ E * t := by
  have h' := h.trans (mul_le_mul_right (hδK.trans hδt.le) _)
  rw [← ENNReal.ofReal_mul hE] at h'
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hE ht)).1 h'

/-- **Part (ii) of `PartBounds`**: the outputs are Lipschitz in `K` and in the input forms. -/
theorem partB (hO : HeatOps.Stmt N) {K : Construction N ε} (hV : Vertices.Stmt N ε K) {n : ℕ}
    {η ν c₁ C₁ r M₀ : ℝ} (hc₁ : 0 < c₁) (hr : 0 ≤ r) (hrν : r ≤ ν) (hrc : r < c₁) (hM₀ : 0 ≤ M₀)
    (hseed : ∀ (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l), GraphsInput q n η ν G →
      ∀ j, 1 ≤ j → j ≤ n → ∀ d, kernANorm (posZ K.b) r (seedZ K H q G j d) ≤ ENNReal.ofReal M₀)
    {H : HaarChart N} {q : ℕ} {Kq Kq' : Kern} {G G' : ℕ → (l : ℕ) → Form N l}
    (hFb : Fluctuation.Body K.params η ν c₁ C₁ Kq) (hFb' : Fluctuation.Body K.params η ν c₁ C₁ Kq')
    (hKq' : InClass η ν Kq') (hG : GraphsInput q n η ν G) (hG' : GraphsInput q n η ν G') {h l : ℕ} (hl : 1 ≤ l)
    (h1 : 1 ≤ l + 2 * h - 2) (h2 : l + 2 * h - 2 ≤ n) {δ : ℝ≥0∞} (hδK : (Kq - Kq').wnorm ν ≤ δ)
    (hδG : ∀ h' ≤ q, ∀ l', 2 ≤ l' → 1 ≤ l' + 2 * h' - 2 → l' + 2 * h' - 2 ≤ l + 2 * h - 2 →
      (G h' l' - G' h' l').wnorm ν ≤ δ) :
    (GprimeZ K H q Kq G h l - GprimeZ K H q Kq' G' h l).wnorm r ≤ ENNReal.ofReal (Lib.Graphs.CB N n c₁ C₁ r M₀) * δ := by
  obtain ⟨hC, hΓ, hm, hmS⟩ := Lib.Graphs.ctxZ K hc₁ hrc hFb
  obtain ⟨-, hΓ', hm', hmS'⟩ := Lib.Graphs.ctxZ K hc₁ hrc hFb'
  have hmc := Lib.Graphs.mcB_nonneg (c₁ := c₁) (r := r) hC
  have hB := Lib.Graphs.BkB_nonneg (n := n) (c₁ := c₁) (r := r) hC hM₀ (2 * n)
  have he := Lib.Graphs.eDB_nonneg (N := N) (n := n) (c₁ := c₁) (r := r) hC hM₀ (2 * n)
  have hCa := CaB_nonneg (n := n) (c₁ := c₁) (r := r) hC hM₀
  have hCb := Lib.Graphs.CbB_nonneg (N := N) (n := n) (c₁ := c₁) (r := r) hC hM₀
  have hCpos : 0 < Lib.Graphs.CB N n c₁ C₁ r M₀ := by unfold Lib.Graphs.CB; linarith
  rcases eq_or_ne δ ⊤ with rfl | hδ
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hCpos).ne']; exact le_top
  set t := δ.toReal
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hδt : δ = ENNReal.ofReal t := (ENNReal.ofReal_toReal hδ).symm
  obtain ⟨hVΓ, hVJ, -⟩ := hFb.2.2.2.2.1 Kq' hKq'
  have hΓd : ∀ e e', |Kq.gamma K.params e e' - Kq'.gamma K.params e e'| ≤
      (C₁ * t) * Real.exp (-(c₁ * ldist e e')) := fun e e' => by
    exact (real_of_wnorm (by positivity) ht0 hδK hδt (hVΓ e e')).trans (le_of_eq (by ring))
  have hJd : ∀ e f, |Kq.jmap K.params e f - Kq'.jmap K.params e f| ≤
      (C₁ * t) * Real.exp (-(c₁ * pdist e.1 (coarseZ K.b f.1))) := fun e f => by
    exact (real_of_wnorm (by positivity) ht0 hδK hδt (hVJ e f)).trans (le_of_eq (by rw [mul_right_comm]; rfl))
  have hneg : ∀ e e' : Link ℤ, -(c₁ * (ldist e e' : ℝ)) ≤ 0 := fun e e' => by
    have := mul_nonneg hc₁.le (Nat.cast_nonneg (α := ℝ) (ldist e e')); linarith
  have hmt : ENNReal.ofReal (4 * (C₁ * t) * Lib.Misc.Sp (c₁ - r)) = ENNReal.ofReal (Lib.Misc.mc c₁ C₁ r * t) := by
    unfold Lib.Misc.mc; congr 1; ring
  have X : DCtx N (posZ K.b) r C₁ (Lib.Misc.mc c₁ C₁ r) t (gammaZ K Kq) (gammaZ K Kq') :=
    { hO := hO, hr := hr, hg0 := hC, hm0 := hmc, ht0 := ht0, hg := hΓ, hg' := hΓ', hm := hm, hm' := hm'
      hgd := fun x y => Lib.Series.abs_le_of_decay hneg hΓd x.1 y.1
      hmd := (Lib.Series.lineNorm_gam_le hrc hΓd).trans hmt.le }
  have hU := Lib.Graphs.ubound hO hV hc₁ hr hrc hM₀ hseed (H := H) hFb hG
  have hU' := Lib.Graphs.ubound hO hV hc₁ hr hrc hM₀ hseed (H := H) hFb' hG'
  have hYY : ∀ j, 1 ≤ j → j ≤ l + 2 * h - 2 → ∀ d, kernANorm (posZ K.b) r
      (fun u => seedZ K H q G j d u - seedZ K H q G' j d u) ≤ ENNReal.ofReal (Lib.Graphs.MdB N n * t) :=
    fun j hj hjj d => (seed_diff_le K H q G G' hr hrν h2 hδG hj hjj d).trans (le_of_eq (by
      rw [hδt, ← ENNReal.ofReal_mul (by positivity)]; rfl))
  have hD := diff_heatU X (hV.1 H q G).1 (hV.1 H q G').1 h2 (Lib.Graphs.BkB_nonneg hC hM₀) (Lib.Graphs.MdB_nonneg N n) hU hU' hYY
  have hb : K.b ≠ 0 := by have := K.three_le_b; omega
  have hb1 : 1 ≤ K.b := by have := K.three_le_b; omega
  have hCt : 0 ≤ C₁ * t := mul_nonneg hC ht0
  have hout := heatOut_dsub hO (posZ K.b) hr (by linarith) hmc hB he ht0 hmS hmS'
    (fun u => (slotS_diff_row hb hrc hCt hJd u).trans hmt.le) (fun c => (slotS_diff_col hrc hCt hJd c).trans hmt.le)
    (Lib.Graphs.heatKmax_le h2) (fun a ha => hU (2 * n) a ha _ h1 h2 l) (fun a ha => hU' (2 * n) a ha _ h1 h2 l)
    (fun a ha => hD (2 * n) a ha _ h1 le_rfl l)
  rw [Lib.Misc.GprimeZ_eq hl h1, Lib.Misc.GprimeZ_eq hl h1]
  have hsub : CKern.toForm (heatOut (gammaZ K Kq) (jZ K Kq) (seedZ K H q G) (l + 2 * h - 2) l) -
      CKern.toForm (heatOut (gammaZ K Kq') (jZ K Kq') (seedZ K H q G') (l + 2 * h - 2) l) =
      CKern.toForm (fun s => heatOut (gammaZ K Kq) (jZ K Kq) (seedZ K H q G) (l + 2 * h - 2) l s -
        heatOut (gammaZ K Kq') (jZ K Kq') (seedZ K H q G') (l + 2 * h - 2) l s) :=
    funext fun es => Lib.Misc.toForm_sub _ _ es
  rw [hsub, hδt, ← ENNReal.ofReal_mul hCpos.le]
  refine (Lib.Graphs.wnorm_toForm_le hb1 hr _).trans (hout.trans (ENNReal.ofReal_le_ofReal ?_))
  have key := out_le2 (n := n) (l := l) (by omega) (by linarith : (1 : ℝ) ≤ 1 + Lib.Misc.mc c₁ C₁ r) hmc hB he
  have : (l.factorial : ℝ) * ((((2 * n : ℕ) : ℝ) + 1) * (((1 + Lib.Misc.mc c₁ C₁ r) ^ l * Lib.Graphs.eDB N n c₁ C₁ r M₀ (2 * n) +
      l * (Lib.Misc.mc c₁ C₁ r * (2 * (1 + Lib.Misc.mc c₁ C₁ r)) ^ (l - 1)) * Lib.Graphs.BkB n c₁ C₁ r M₀ (2 * n)) * t)) ≤
      Lib.Graphs.CbB N n c₁ C₁ r M₀ * t := by
    unfold Lib.Graphs.CbB
    rw [show ∀ a b c : ℝ, a * (b * (c * t)) = a * (b * c) * t from fun a b c => by ring]
    exact mul_le_mul_of_nonneg_right key ht0
  refine this.trans (mul_le_mul_of_nonneg_right ?_ ht0)
  unfold Lib.Graphs.CB; linarith

/-- **l.graphs (i)-(ii)**. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.Vertices.Stmt N ε K) →
    (_root_.YMFlow.M2.HeatOps.Stmt N) → (_root_.YMFlow.M2.HeatRec.Stmt N) → (_root_.YMFlow.M2.HeatGauss.Stmt N ε K) →
      (_root_.YMFlow.Fluctuation.Stmt N ε K) → _root_.YMFlow.M2.GraphsBound.Stmt N ε K := by
  intro N ε K hV hO _ _ hF
  refine ⟨partDep K, ?_⟩
  intro n η ν hη hη1 hν
  obtain ⟨c₁, C₁, hc₁, hFl⟩ := hF η ν hη hη1 hν
  have hr : 0 < min ν (c₁ / 2) := lt_min hν (by linarith)
  have hrν : min ν (c₁ / 2) ≤ ν := min_le_left _ _
  have hrc : min ν (c₁ / 2) < c₁ := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨M₀, hM₀, hseed⟩ := Lib.OneStep.seed_bound hV n hη hr.le hrν
  refine ⟨min ν (c₁ / 2), Lib.Graphs.CB N n c₁ C₁ (min ν (c₁ / 2)) M₀, hr, fun H q Kq G hKq hG => ?_,
    fun H q Kq Kq' G G' hKq hKq' hG hG' h l hl h1 h2 δ hδK hδG => ?_⟩
  · exact Lib.Graphs.partA hO hV hc₁ hr.le hrc hM₀ hseed (hFl Kq hKq) hG
  · exact partB hO hV hc₁ hr.le hrν hrc hM₀ hseed (hFl Kq hKq) (hFl Kq' hKq') hKq' hG hG' hl h1 h2 hδK hδG

end YMFlow.M2.Proofs.GraphsBound
