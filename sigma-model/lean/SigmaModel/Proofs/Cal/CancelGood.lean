module

public import SigmaModel.Statements.Cal.Cancel
public import SigmaModel.Statements.Cal.Assembly

/-!
# l.cal.cancel on good patches, P2:L4963–4971

From the analytic statement and the recurrence: the order of the exponent a₀, the lag and
the noise order M closes.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal NNReal

noncomputable section

private theorem cancel_log_poly (m e K : ℝ) (hm : 0 < m) (he : 0 < e) (hK : 0 < K) :
    ∃ b₀ : ℝ, 2 ≤ b₀ ∧ ∀ b ≥ b₀, (1+logScale b)^m * b^(-e) ≤ K := by
  let q := e/(2*m)
  have hq : 0 < q := by positivity
  let K1 := 1+2/q
  have hK1 : 0 < K1 := by positivity
  refine ⟨max 2 ((K1^m/K)^(2/e)), le_max_left _ _, fun b hb => ?_⟩
  have hb2 : 2 ≤ b := (le_max_left _ _).trans hb
  have hb0 : 0 < b := by linarith
  have h1 : logScale b ≤ 2*(b^q/q) := by
    have h := Real.log_le_rpow_div hb0.le hq
    have h' : Real.log (2+b) ≤ Real.log (b^2) := Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_pow] at h'
    push_cast at h'
    unfold logScale
    linarith
  have hbq : 1 ≤ b^q := Real.one_le_rpow (by linarith) hq.le
  have h2 : 1+logScale b ≤ K1*b^q := by
    have : K1*b^q = b^q + 2*(b^q/q) := by simp only [K1]; ring
    linarith
  have h0 : 0 ≤ 1+logScale b := by
    have : 0 ≤ Real.log (2+b) := Real.log_nonneg (by linarith)
    unfold logScale; linarith
  have h3 : (1+logScale b)^m ≤ K1^m*b^(e/2) := by
    refine (Real.rpow_le_rpow h0 h2 hm.le).trans_eq ?_
    rw [Real.mul_rpow hK1.le (by positivity), ← Real.rpow_mul hb0.le]
    congr 2
    simp only [q]; field_simp
  have h4 : K1^m/K ≤ b^(e/2) := by
    have h := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hb)
      (by positivity : 0 ≤ e/2)
    rwa [← Real.rpow_mul (by positivity), show 2/e*(e/2) = 1 by field_simp, Real.rpow_one] at h
  calc (1+logScale b)^m * b^(-e) ≤ K1^m*b^(e/2)*b^(-e) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = K1^m*b^(-(e/2)) := by
        rw [mul_assoc, ← Real.rpow_add hb0]; congr 2; ring
    _ ≤ K := by
        rw [Real.rpow_neg hb0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        rwa [div_le_iff₀ hK, mul_comm] at h4

/-- The arithmetic of P2:L4963-4971. -/
private theorem cancel_finish (a₀ N C₁ CR Dlag b : ℝ) (h : ℕ) (a c' : ℕ → ℝ) (f : ℝ)
    (hC₁ : 0 < C₁) (hCR : 0 < CR) (hb1 : 1 ≤ b)
    (hD : a₀+N ≤ Dlag*Real.log (4/3)) (hh0 : 0 < h)
    (hlow : Dlag*Real.log b ≤ h) (hhb : (h : ℝ) ≤ b)
    (hnon : ∀ j < h, 0 ≤ a j ∧ 0 ≤ c' j)
    (hc0 : c' 0 ≤ C₁*h*b^(-(N+1))) (hlast : a (h-1) ≤ C₁*b^a₀)
    (h0 : a 0 + c' 0 ≤ CR*(c' 0 + (3/4 : ℝ)^(h-1)*a (h-1)))
    (h14 : (1+logScale b)*b^(-(1/4 : ℝ)) ≤ 1)
    (hF' : f ≤ c' 0 + C₁*(1+logScale b)*b^(-(1/4 : ℝ))*a 0 + C₁*h*b^(-(N+1))) :
    f ≤ (2*C₁+C₁*(CR*(C₁+4/3*C₁)))*b^(-N) := by
  have hbpos : 0 < b := by linarith
  have hlb0 : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hlog : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have hs1 : C₁*h*b^(-(N+1)) ≤ C₁*b^(-N) := by
    have e : b^(-(N+1)) = b^(-N)/b := by
      rw [show -(N+1) = -N-1 by ring, Real.rpow_sub hbpos, Real.rpow_one]
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    rw [mul_div_assoc', div_le_iff₀ hbpos, mul_comm]
    exact mul_le_mul_of_nonneg_left hhb (by positivity)
  have hs2 : (3/4 : ℝ)^(h-1)*a (h-1) ≤ 4/3*C₁*b^(-N) := by
    have e1 : (3/4 : ℝ)^(h-1) = 4/3*(3/4 : ℝ)^h := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hh0.ne'
      rw [hk, Nat.succ_sub_one, pow_succ]; ring
    have e2 : (3/4 : ℝ)^h ≤ b^(-(a₀+N)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3/4),
        Real.rpow_def_of_pos hbpos]
      apply Real.exp_le_exp.mpr
      have e3 : Real.log (3/4) = -Real.log (4/3) := by
        rw [← Real.log_inv]; norm_num
      rw [e3]
      have e5 := mul_le_mul_of_nonneg_left hlow hlog.le
      have e6 := mul_le_mul_of_nonneg_right hD hlb0
      linarith
    calc (3/4 : ℝ)^(h-1)*a (h-1) ≤ (4/3*b^(-(a₀+N)))*(C₁*b^a₀) := by
          rw [e1]
          exact mul_le_mul (mul_le_mul_of_nonneg_left e2 (by norm_num)) hlast
            (hnon _ (by omega)).1 (by positivity)
      _ = 4/3*C₁*(b^(-(a₀+N))*b^a₀) := by ring
      _ = 4/3*C₁*b^(-N) := by rw [← Real.rpow_add hbpos]; congr 2; ring
  have hsum : a 0 + c' 0 ≤ CR*(C₁+4/3*C₁)*b^(-N) := by
    refine h0.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCR.le
    linarith
  have hca := (hnon 0 hh0).2
  have ha0 : a 0 ≤ CR*(C₁+4/3*C₁)*b^(-N) := by linarith
  have hmid : C₁*(1+logScale b)*b^(-(1/4 : ℝ))*a 0 ≤ C₁*(CR*(C₁+4/3*C₁)*b^(-N)) := by
    rw [mul_assoc C₁]
    calc C₁*((1+logScale b)*b^(-(1/4 : ℝ)))*a 0 ≤ C₁*1*a 0 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h14 hC₁.le) (hnon 0 hh0).1
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left ha0 hC₁.le
  linarith

/-- Both lags of `CalCancel` lie in the window of `CalCancelAnalytic`. -/
private theorem cancel_lag (Dlag b : ℝ) (h : ℕ) (hDpos : 0 < Dlag) (hb1 : 1 ≤ b)
    (hDl : Dlag ≤ Real.log b)
    (h2 : (1+logScale b)^(2:ℝ)*b^(-(1:ℝ)) ≤ 1/(Dlag+2))
    (hlag : h = ⌈Dlag*Real.log b⌉₊ ∨ h = longLag b) :
    h ≤ ⌈Dlag*logScale b + logScale b^2⌉₊ ∧ Dlag*Real.log b ≤ h ∧ (h : ℝ) ≤ b := by
  have hbpos : 0 < b := by linarith
  have hlb : Real.log b ≤ logScale b := Real.log_le_log hbpos (by linarith)
  have hlb0 : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hls0 : 0 ≤ logScale b := hlb0.trans hlb
  have hup : h ≤ ⌈Dlag*logScale b + logScale b^2⌉₊ := by
    rcases hlag with e | e
    · rw [e]
      have := mul_le_mul_of_nonneg_left hlb hDpos.le
      exact Nat.ceil_mono (by linarith [sq_nonneg (logScale b)])
    · rw [e]; exact Nat.ceil_mono (by linarith [mul_nonneg hDpos.le hls0])
  refine ⟨hup, ?_, ?_⟩
  · rcases hlag with e | e
    · rw [e]; exact Nat.le_ceil _
    · rw [e]
      refine le_trans ?_ (Nat.le_ceil _)
      have := mul_le_mul (hDl.trans hlb) hlb hlb0 hls0
      linarith [sq (logScale b)]
  · have h1 : (h : ℝ) ≤ Dlag*logScale b + logScale b^2 + 1 :=
      le_trans (Nat.cast_le.mpr hup) (Nat.ceil_lt_add_one (by positivity)).le
    rw [Real.rpow_neg hbpos.le, Real.rpow_one, ← div_eq_mul_inv, div_le_div_iff₀ hbpos
      (by positivity), one_mul] at h2
    have h3 : (1+logScale b)^(2:ℝ) = (1+logScale b)^2 := by norm_cast
    rw [h3] at h2
    nlinarith [mul_nonneg hDpos.le hls0, mul_nonneg hDpos.le (sq_nonneg (logScale b))]

/-- The bound of l.cal.cancel on good patches, P2:L4963-4971, from the analytic statement and
the recurrence: the order a₀, Dmin, M of the constants closes. -/
theorem Cal.cancelGood_of (ha : CalCancelAnalytic.Stmt) (hr : CalCancelRecur.Stmt) :
    ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (N : ℝ), 0 < N →
    ∀ (l : ℕ) (B C c : ℝ) (P : ℕ), 0 < B → 0 < C → 0 < c →
    ∃ Dmin : ℝ, 0 < Dmin ∧ ∀ Dlag ≥ Dmin,
    ∃ m₁ b₀ C₁ : ℝ, 0 < m₁ ∧ 1 ≤ b₀ ∧ 0 < C₁ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ (i₀ i₁ : Fin (s.J+1)), i₀ < i₁ →
    let b := D.b i₀.val
    b₀ ≤ b →
    (i₁.val-i₀.val = ⌈Dlag*Real.log b⌉₊ ∨ i₁.val-i₀.val = longLag b) →
    ∀ (mode : Option Bool)
      (child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc)
      (F : TensorTests s l), TestPropagation r E mode child l i₀ i₁ F →
    TestBounds D r l i₀ i₁ B C c P F →
    (∀ y e, F i₁ y (fun _ => e) = 0) →
    ∀ y, ∀ V ∈ levelSupport D r.t true i₁,
      cancelGood i₁ y ⌈m₁*logScale b⌉₊ (b^(-(1/4 : ℝ))) V → ‖F i₁ y V‖ ≤ C₁*b^(-N) := by
  unfold CalCancelAnalytic.Stmt at ha
  apply Cal.forLargeRules_mono _ ha
  intro r _ ⟨H₀, hH₀, ha⟩
  refine ⟨H₀, hH₀, fun N hN l B C c P hB hC hc => ?_⟩
  obtain ⟨a₀, K, ha₀, hK, ha⟩ := ha l B C c P hB hC hc
  obtain ⟨δ₀, CR, hδ₀, hCR, hrec⟩ := hr K hK.le
  have hlog : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  refine ⟨(a₀+N)/Real.log (4/3), by positivity, fun Dlag hD => ?_⟩
  have hDpos : 0 < Dlag := lt_of_lt_of_le (by positivity) hD
  obtain ⟨m₁, b₁, C₁, hm₁, hb₁, hC₁, ha⟩ := ha (N+1) Dlag (by linarith) hDpos
  obtain ⟨b₂, hb₂, hp₂⟩ := cancel_log_poly m₁ (1/2) (δ₀/C₁) hm₁ (by norm_num) (by positivity)
  obtain ⟨b₃, hb₃, hp₃⟩ := cancel_log_poly 1 (1/4) 1 one_pos (by norm_num) one_pos
  obtain ⟨b₄, hb₄, hp₄⟩ := cancel_log_poly 2 1 (1/(Dlag+2)) (by norm_num) (by norm_num)
    (by positivity)
  refine ⟨m₁, max b₁ (max b₂ (max b₃ (max b₄ (Real.exp Dlag)))),
    2*C₁+C₁*(CR*(C₁+4/3*C₁)), hm₁, hb₁.trans (le_max_left _ _), by positivity, ?_⟩
  intro s hs D hH E hE i₀ i₁ hi b hb hlag mode child F hF hT hvan y V hV hg
  simp only [max_le_iff] at hb
  obtain ⟨hbb1, hbb2, hbb3, hbb4, hbb5⟩ := hb
  have hb1 : 1 ≤ b := by linarith
  have hbpos : 0 < b := by linarith
  have hDl : Dlag ≤ Real.log b := (Real.le_log_iff_exp_le hbpos).mpr hbb5
  obtain ⟨hup, hlow, hhb⟩ := cancel_lag Dlag b _ hDpos hb1 hDl (hp₄ b hbb4) hlag
  have hh0 : 0 < i₁.val-i₀.val := by have := Fin.lt_def.mp hi; omega
  obtain ⟨a, c', hnon, hc0, hlast, hra, hrc', hfin⟩ :=
    ha s hs D hH E hE i₀ i₁ hi hbb1 hup mode child F hF hT hvan y
  have hls : 0 ≤ 1+logScale b := by
    have : 0 ≤ Real.log (2+b) := Real.log_nonneg (by linarith)
    unfold logScale; linarith
  have hδ : C₁*(1+logScale b)^m₁*b^(-(1/2 : ℝ)) ≤ δ₀ := by
    have h1 := mul_le_mul_of_nonneg_left (hp₂ b hbb2) hC₁.le
    rwa [mul_div_cancel₀ _ hC₁.ne', ← mul_assoc] at h1
  have h0 := hrec _ (by positivity) hδ _ hh0 a c' hnon hra hrc' 0 hh0
  rw [pow_zero, one_mul] at h0
  have h14 := hp₃ b hbb3
  rw [Real.rpow_one] at h14
  have hD' : a₀+N ≤ Dlag*Real.log (4/3) := by rwa [ge_iff_le, div_le_iff₀ hlog] at hD
  exact cancel_finish a₀ N C₁ CR Dlag b _ a c' _ hC₁ hCR hb1 hD' hh0 hlow hhb hnon hc0 hlast h0 h14
    (hfin V hV hg)

end
end SigmaModel
